import LatticeScorecard

/-!
EVERY lattice with modulus 2^q gets an exact qubit circuit made only of
Hadamard gates followed by multi-controlled X gates, with no helper qubit.
-/

open Finset LatticeFourier LatticeGates

namespace LatticeQubits

variable {d q : ℕ}

/-- Qubit (i, t) is bit t (weight 2^t) of coordinate i. -/
abbrev Qubit (d q : ℕ) := Fin d × Fin q
abbrev Bits (d q : ℕ) := Qubit d q → Bool

instance : NeZero (2 ^ q) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- Binary value of each register. -/
def dec (b : Bits d q) : V (2 ^ q) d :=
  fun i => ∑ t : Fin q, if b (i, t) then (2 : ZMod (2 ^ q)) ^ (t : ℕ) else 0

/-! ### Multi-controlled X -/

structure MCX (d q : ℕ) where
  ctrl : Finset (Qubit d q)
  tgt : Qubit d q
  ok : tgt ∉ ctrl

def MCX.act (g : MCX d q) (b : Bits d q) : Bits d q :=
  if ∀ c ∈ g.ctrl, b c = true then Function.update b g.tgt (!b g.tgt) else b

/-- Each MCX gate is its own inverse, hence a basis permutation (unitary). -/
theorem MCX.act_involutive (g : MCX d q) : Function.Involutive g.act := by
  intro b
  unfold MCX.act
  by_cases h : ∀ c ∈ g.ctrl, b c = true
  · have h' : ∀ c ∈ g.ctrl, Function.update b g.tgt (!b g.tgt) c = true := by
      intro c hc
      rw [Function.update_of_ne (fun e => g.ok (by rw [← e]; exact hc))]
      exact h c hc
    rw [if_pos h, if_pos h']
    simp
  · rw [if_neg h, if_neg h]

/-- Gates are applied in list order. -/
def runX : List (MCX d q) → Bits d q → Bits d q
  | [], b => b
  | g :: gs, b => runX gs (g.act b)

lemma runX_append (a c : List (MCX d q)) (b : Bits d q) :
    runX (a ++ c) b = runX c (runX a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons g gs ih => exact ih _

/-! ### Controlled increment by 2^s -/

def flipIf (C : Finset (Qubit d q)) (x : Qubit d q) : List (MCX d q) :=
  if h : x ∈ C then [] else [⟨C, x, h⟩]

/-- Add 2^s to register i when all of C are 1 (C must avoid bits ≥ s of register i).
`n` is the number of bits from s upward. -/
def inc (i : Fin d) : (n s : ℕ) → Finset (Qubit d q) → List (MCX d q)
  | 0, _, _ => []
  | n + 1, s, C =>
    if h : s < q then
      inc i n (s + 1) (insert (i, ⟨s, h⟩) C) ++ flipIf C (i, ⟨s, h⟩)
    else []

lemma inc_length (i : Fin d) : ∀ (n s : ℕ) (C : Finset (Qubit d q)),
    (inc i n s C).length ≤ n := by
  intro n
  induction n with
  | zero => intro s C; simp [inc]
  | succ n ih =>
    intro s C
    rw [inc]
    split_ifs with h
    · rw [List.length_append]
      have hf : (flipIf C (i, ⟨s, h⟩)).length ≤ 1 := by
        unfold flipIf; split_ifs <;> simp
      exact Nat.add_le_add (ih _ _) hf
    · simp

def Avoids (C : Finset (Qubit d q)) (i : Fin d) (s : ℕ) : Prop :=
  ∀ c ∈ C, c.1 = i → c.2.val < s

/-- The value 2^t of one bit, flipped. -/
lemma dec_update (b : Bits d q) (i : Fin d) (t : Fin q) (v : Bool) (j : Fin d) :
    dec (Function.update b (i, t) v) j
      = dec b j + if j = i then
          (if v then (2 : ZMod (2 ^ q)) ^ (t : ℕ) else 0)
            - (if b (i, t) then (2 : ZMod (2 ^ q)) ^ (t : ℕ) else 0) else 0 := by
  unfold dec
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl, ← sum_erase_add _ _ (mem_univ t), ← sum_erase_add _ _ (mem_univ t)]
    have : ∑ x ∈ univ.erase t, (if Function.update b (j, t) v (j, x) then
          (2 : ZMod (2 ^ q)) ^ (x : ℕ) else 0)
        = ∑ x ∈ univ.erase t, (if b (j, x) then (2 : ZMod (2 ^ q)) ^ (x : ℕ) else 0) := by
      refine sum_congr rfl (fun x hx => ?_)
      rw [Function.update_of_ne]
      intro e
      exact (mem_erase.1 hx).1 (congrArg Prod.snd e)
    rw [this, Function.update_self]; ring
  · rw [if_neg hj, add_zero]
    refine sum_congr rfl (fun x _ => ?_)
    rw [Function.update_of_ne]
    intro e
    exact hj (congrArg Prod.fst e)

lemma two_pow_q : (2 : ZMod (2 ^ q)) ^ q = 0 := by
  have := ZMod.natCast_self (2 ^ q)
  push_cast at this
  exact this

lemma inc_spec (i : Fin d) : ∀ (n s : ℕ) (C : Finset (Qubit d q)), n + s = q →
    Avoids C i s → ∀ b : Bits d q,
    (∀ j, dec (runX (inc i n s C) b) j
        = dec b j + if j = i ∧ (∀ c ∈ C, b c = true) then (2 : ZMod (2 ^ q)) ^ s else 0)
    ∧ (∀ x : Qubit d q, (x.1 = i → x.2.val < s) → runX (inc i n s C) b x = b x) := by
  intro n
  induction n with
  | zero =>
    intro s C hs _ b
    have : s = q := by omega
    subst this
    simp [inc, runX, two_pow_q]
  | succ n ih =>
    intro s C hs hC b
    have h : s < q := by omega
    set x0 : Qubit d q := (i, ⟨s, h⟩) with hx0
    have hx0C : x0 ∉ C := fun hm => lt_irrefl s (hC x0 hm rfl)
    have hC' : Avoids (insert x0 C) i (s + 1) := by
      intro c hc hci
      rcases mem_insert.1 hc with rfl | hc
      · simp [hx0]
      · exact Nat.lt_succ_of_lt (hC c hc hci)
    obtain ⟨hv, hfix⟩ := ih (s + 1) (insert x0 C) (by omega) hC' b
    set b1 := runX (inc i n (s + 1) (insert x0 C)) b with hb1
    have hrun : runX (inc i (n + 1) s C) b = MCX.act ⟨C, x0, hx0C⟩ b1 := by
      rw [inc, dif_pos h, runX_append, ← hx0, ← hb1, flipIf, dif_neg hx0C]
      rfl
    have hx0b : b1 x0 = b x0 := hfix x0 (fun _ => by simp [hx0])
    have hCb : ∀ c ∈ C, b1 c = b c := fun c hc =>
      hfix c (fun hci => Nat.lt_succ_of_lt (hC c hc hci))
    have hcond : (∀ c ∈ C, b1 c = true) ↔ (∀ c ∈ C, b c = true) :=
      forall₂_congr (fun c hc => by rw [hCb c hc])
    constructor
    · intro j
      rw [hrun]
      unfold MCX.act
      dsimp only
      by_cases hall : ∀ c ∈ C, b c = true
      · rw [if_pos (hcond.2 hall), hx0, dec_update, ← hx0, hv j, hx0b]
        by_cases hj : j = i
        · have h2 : j = i ∧ ∀ c ∈ C, b c = true := ⟨hj, hall⟩
          cases hb : b x0
          · have h1 : ¬(j = i ∧ ∀ c ∈ insert x0 C, b c = true) := by
              intro hh
              rw [hh.2 x0 (mem_insert_self _ _)] at hb; cases hb
            rw [if_neg h1, if_pos hj, if_pos h2]
            simp
          · have h1 : j = i ∧ ∀ c ∈ insert x0 C, b c = true := by
              refine ⟨hj, fun c hc => ?_⟩
              rcases mem_insert.1 hc with rfl | hc
              · exact hb
              · exact hall c hc
            rw [if_pos h1, if_pos hj, if_pos h2]
            simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, pow_succ]
            ring
        · have h1 : ¬(j = i ∧ ∀ c ∈ insert x0 C, b c = true) := fun h => hj h.1
          have h2 : ¬(j = i ∧ ∀ c ∈ C, b c = true) := fun h => hj h.1
          rw [if_neg h1, if_neg hj, if_neg h2, add_zero]
      · rw [if_neg (mt hcond.1 hall), hv j, if_neg, if_neg]
        · exact fun hh => hall hh.2
        · exact fun hh => hall (fun c hc => hh.2 c (mem_insert_of_mem hc))
    · intro x hx
      rw [hrun]
      have h1 : b1 x = b x := hfix x (fun e => Nat.lt_succ_of_lt (hx e))
      have hne : x ≠ x0 := by
        intro e
        subst e
        exact lt_irrefl s (hx rfl)
      unfold MCX.act
      dsimp only
      split_ifs
      · rw [Function.update_of_ne hne, h1]
      · exact h1

/-! ### Controlled addition of any constant -/

/-- Add Σ_{s ∈ l} 2^s. -/
def addList (i : Fin d) (C : Finset (Qubit d q)) : List ℕ → List (MCX d q)
  | [] => []
  | s :: l => inc i (q - s) s C ++ addList i C l

lemma addList_spec (i : Fin d) (C : Finset (Qubit d q)) (lo : ℕ) (hC : Avoids C i lo) :
    ∀ (l : List ℕ), (∀ s ∈ l, lo ≤ s ∧ s ≤ q) → ∀ b : Bits d q,
    (∀ j, dec (runX (addList i C l) b) j = dec b j +
        if j = i ∧ (∀ c ∈ C, b c = true)
        then (l.map (fun s => (2 : ZMod (2 ^ q)) ^ s)).sum else 0)
    ∧ (∀ x : Qubit d q, (x.1 = i → x.2.val < lo) → runX (addList i C l) b x = b x) := by
  intro l
  induction l with
  | nil => intro _ b; simp [addList, runX]
  | cons s l ih =>
    intro hl b
    obtain ⟨hlo, hsq⟩ := hl s (by simp)
    have hCs : Avoids C i s := fun c hc e => lt_of_lt_of_le (hC c hc e) hlo
    obtain ⟨hv, hfix⟩ := inc_spec i (q - s) s C (by omega) hCs b
    set b1 := runX (inc i (q - s) s C) b with hb1
    obtain ⟨hv2, hfix2⟩ := ih (fun t ht => hl t (by simp [ht])) b1
    have hcond : (∀ c ∈ C, b1 c = true) ↔ (∀ c ∈ C, b c = true) :=
      forall₂_congr (fun c hc => by rw [hfix c (hCs c hc)])
    constructor
    · intro j
      simp only [addList, runX_append, ← hb1, hv2 j, hv j, hcond, List.map_cons,
        List.sum_cons]
      split_ifs <;> ring
    · intro x hx
      simp only [addList, runX_append, ← hb1]
      rw [hfix2 x hx, hfix x (fun e => lt_of_lt_of_le (hx e) hlo)]

/-- Add the constant c (mod 2^q) to register i, controlled by C. -/
def addConst (i : Fin d) (C : Finset (Qubit d q)) (c : ℕ) : List (MCX d q) :=
  addList i C ((c % 2 ^ q).bitIndices)

lemma addConst_spec (i : Fin d) (C : Finset (Qubit d q)) (lo c : ℕ) (hC : Avoids C i lo)
    (hc : ∀ s ∈ (c % 2 ^ q).bitIndices, lo ≤ s) (b : Bits d q) :
    (∀ j, dec (runX (addConst i C c) b) j = dec b j +
        if j = i ∧ (∀ x ∈ C, b x = true) then (c : ZMod (2 ^ q)) else 0)
    ∧ (∀ x : Qubit d q, (x.1 = i → x.2.val < lo) → runX (addConst i C c) b x = b x) := by
  have hsum : (((c % 2 ^ q).bitIndices).map (fun s => (2 : ZMod (2 ^ q)) ^ s)).sum
      = (c : ZMod (2 ^ q)) := by
    have h := congrArg (Nat.cast : ℕ → ZMod (2 ^ q))
      (Nat.sum_map_two_pow_bitIndices (c % 2 ^ q))
    rw [Nat.cast_list_sum, List.map_map, ZMod.natCast_mod] at h
    rw [← h]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    simp
  have hle : ∀ s ∈ (c % 2 ^ q).bitIndices, lo ≤ s ∧ s ≤ q := by
    intro s hs
    refine ⟨hc s hs, ?_⟩
    have h1 : 2 ^ s ≤ c % 2 ^ q := Nat.two_pow_le_of_mem_bitIndices hs
    have h2 : c % 2 ^ q < 2 ^ q := Nat.mod_lt _ (by positivity)
    exact le_of_lt ((Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt h1 h2))
  obtain ⟨h1, h2⟩ := addList_spec i C lo hC _ hle b
  exact ⟨fun j => by rw [addConst, h1 j, hsum], h2⟩

lemma addList_length (i : Fin d) (C : Finset (Qubit d q)) (l : List ℕ) :
    (addList i C l).length ≤ l.length * q := by
  induction l with
  | nil => simp [addList]
  | cons s l ih =>
    rw [addList, List.length_append, List.length_cons, add_mul, one_mul, add_comm]
    exact Nat.add_le_add ih (le_trans (inc_length _ _ _ _) (Nat.sub_le _ _))

lemma addConst_length (i : Fin d) (C : Finset (Qubit d q)) (c : ℕ) :
    (addConst i C c).length ≤ q ^ 2 := by
  have h : ((c % 2 ^ q).bitIndices).length ≤ q := by
    have hsub : ((c % 2 ^ q).bitIndices).toFinset ⊆ range q := by
      intro s hs
      rw [List.mem_toFinset] at hs
      have h1 : 2 ^ s ≤ c % 2 ^ q := Nat.two_pow_le_of_mem_bitIndices hs
      have h2 : c % 2 ^ q < 2 ^ q := Nat.mod_lt _ (by positivity)
      exact mem_range.2 ((Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt h1 h2))
    have := card_le_card hsub
    rwa [List.toFinset_card_of_nodup Nat.bitIndices_nodup, card_range] at this
  rw [sq]
  exact le_trans (addList_length _ _ _) (Nat.mul_le_mul_right _ h)

/-! ### Which linear maps do MCX circuits implement? -/

abbrev M (d q : ℕ) := Matrix (Fin d) (Fin d) (ZMod (2 ^ q))

/-- `Impl n A`: a circuit of at most n·q³ MCX gates maps |z⟩ to |A z⟩.
(n counts elementary row operations.) -/
def Impl (n : ℕ) (A : M d q) : Prop :=
  ∃ gs : List (MCX d q), gs.length ≤ n * q ^ 3 ∧ ∀ b, dec (runX gs b) = A.mulVec (dec b)

lemma Impl_one : Impl 0 (1 : M d q) := ⟨[], by simp, fun b => by simp [runX]⟩

lemma Impl_mul {m n : ℕ} {A B : M d q} (hA : Impl m A) (hB : Impl n B) :
    Impl (m + n) (A * B) := by
  obtain ⟨a, la, ha⟩ := hA
  obtain ⟨c, lc, hc⟩ := hB
  refine ⟨c ++ a, ?_, fun b => by rw [runX_append, ha, hc, Matrix.mulVec_mulVec]⟩
  rw [List.length_append, add_mul, add_comm]
  exact Nat.add_le_add la lc

lemma Impl_mono {m n : ℕ} {A : M d q} (hA : Impl m A) (h : m ≤ n) : Impl n A := by
  obtain ⟨a, la, ha⟩ := hA
  exact ⟨a, le_trans la (Nat.mul_le_mul_right _ h), ha⟩

/-- Row addition: z_i += c * z_j -/
def addRow (i j : Fin d) (c : ZMod (2 ^ q)) : M d q := 1 + Matrix.single i j c

/-- Row scaling: z_i *= u -/
def scaleRow (i : Fin d) (u : ZMod (2 ^ q)) : M d q := 1 + Matrix.single i i (u - 1)

lemma one_add_single_mulVec (i j : Fin d) (c : ZMod (2 ^ q)) (z : V (2 ^ q) d)
    (k : Fin d) :
    ((1 : M d q) + Matrix.single i j c).mulVec z k
      = z k + if k = i then c * z j else 0 := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.single_mulVec]
  simp [Function.update_apply]

/-- Add (w * 2^t) controlled by each listed bit t of register j. -/
def addBits (i j : Fin d) (w : ℕ) : List (Fin q) → List (MCX d q)
  | [] => []
  | t :: l => addConst i {(j, t)} (w * 2 ^ (t : ℕ)) ++ addBits i j w l

lemma addRow_circuit {i j : Fin d} (hij : i ≠ j) (w : ℕ) :
    ∀ (l : List (Fin q)) (b : Bits d q),
    (∀ k, dec (runX (addBits i j w l) b) k = dec b k + if k = i then
        (l.map (fun t => if b (j, t) then (w : ZMod (2 ^ q)) * 2 ^ (t : ℕ) else 0)).sum
        else 0) := by
  intro l
  induction l with
  | nil => intro b k; simp [addBits, runX]
  | cons t l ih =>
    intro b k
    have hA : Avoids ({(j, t)} : Finset (Qubit d q)) i 0 := by
      intro c hc e
      rw [mem_singleton] at hc; subst hc
      exact absurd e.symm hij
    obtain ⟨hv, hfix⟩ := addConst_spec i {(j, t)} 0 (w * 2 ^ (t : ℕ)) hA
      (fun _ _ => Nat.zero_le _) b
    set b1 := runX (addConst i {(j, t)} (w * 2 ^ (t : ℕ))) b with hb1
    have hj : ∀ s : Fin q, b1 (j, s) = b (j, s) :=
      fun s => hfix (j, s) (fun e => absurd e.symm hij)
    simp only [addBits, runX_append, ← hb1]
    rw [ih b1 k, hv k]
    simp only [hj, List.map_cons, List.sum_cons, mem_singleton, forall_eq]
    by_cases hk : k = i
    · cases b (j, t) <;> simp [hk]; ring
    · simp [hk]

theorem Impl_addRow {i j : Fin d} (hij : i ≠ j) (c : ZMod (2 ^ q)) :
    Impl 1 (addRow i j c) := by
  have len : ∀ l : List (Fin q), (addBits i j c.val l).length ≤ l.length * q ^ 2 := by
    intro l
    induction l with
    | nil => simp [addBits]
    | cons t l ih =>
      rw [addBits, List.length_append, List.length_cons, add_mul, one_mul, add_comm]
      exact Nat.add_le_add ih (addConst_length _ _ _)
  refine ⟨addBits i j c.val (List.finRange q), ?_, fun b => ?_⟩
  · have := len (List.finRange q)
    rw [List.length_finRange] at this
    rwa [one_mul, pow_succ']
  funext k
  rw [addRow_circuit hij, addRow, one_add_single_mulVec]
  congr 1
  split_ifs
  · rw [← Fin.sum_univ_def, ZMod.natCast_zmod_val]
    unfold dec
    rw [mul_sum]
    refine sum_congr rfl (fun t _ => ?_)
    split_ifs <;> simp
  · rfl

/-- In-place multiplication by 1 + w with w even: process bits from high to low. -/
lemma bitIndices_ge (w t : ℕ) (hw : 2 ∣ w) :
    ∀ s ∈ ((w * 2 ^ t) % 2 ^ q).bitIndices, t + 1 ≤ s := by
  intro s hs
  by_contra hlt
  have hdvd : 2 ^ (t + 1) ∣ w * 2 ^ t := by
    obtain ⟨v, rfl⟩ := hw
    exact ⟨v, by ring⟩
  have h1 := Nat.mem_bitIndices.1 hs
  have hst : s < t + 1 := by omega
  rw [Nat.testBit_mod_two_pow] at h1
  have h2 : (w * 2 ^ t).testBit s = false := by
    obtain ⟨v, hv⟩ := hdvd
    rw [hv, Nat.testBit_two_pow_mul]
    simp [Nat.not_le.2 hst]
  simp [h2] at h1

def scaleBits (i : Fin d) (w : ℕ) : (n : ℕ) → n ≤ q → List (MCX d q)
  | 0, _ => []
  | n + 1, h =>
    addConst i {(i, ⟨n, h⟩)} (w * 2 ^ n) ++ scaleBits i w n (Nat.le_of_succ_le h)

/-- Value of the lowest n bits. -/
def low (b : Bits d q) (i : Fin d) (n : ℕ) : ZMod (2 ^ q) :=
  ∑ t ∈ univ.filter (fun t : Fin q => t.val < n),
    if b (i, t) then (2 : ZMod (2 ^ q)) ^ (t : ℕ) else 0

lemma low_succ (b : Bits d q) (i : Fin d) (n : ℕ) (h : n < q) :
    low b i (n + 1) = low b i n + if b (i, ⟨n, h⟩) then 2 ^ n else 0 := by
  unfold low
  have : univ.filter (fun t : Fin q => t.val < n + 1)
      = insert ⟨n, h⟩ (univ.filter (fun t : Fin q => t.val < n)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

lemma scale_circuit (i : Fin d) (w : ℕ) (hw : 2 ∣ w) :
    ∀ (n : ℕ) (h : n ≤ q) (b : Bits d q) (k : Fin d),
    dec (runX (scaleBits i w n h) b) k
      = dec b k + if k = i then (w : ZMod (2 ^ q)) * low b i n else 0 := by
  intro n
  induction n with
  | zero => intro h b k; simp [scaleBits, runX, low]
  | succ n ih =>
    intro h b k
    have hn : n < q := h
    have hA : Avoids ({(i, ⟨n, hn⟩)} : Finset (Qubit d q)) i (n + 1) := by
      intro c hc _
      rw [mem_singleton] at hc; subst hc
      exact Nat.lt_succ_self n
    obtain ⟨hv, hfix⟩ := addConst_spec i {(i, ⟨n, hn⟩)} (n + 1) (w * 2 ^ n) hA
      (bitIndices_ge w n hw) b
    set b1 := runX (addConst i {(i, ⟨n, hn⟩)} (w * 2 ^ n)) b with hb1
    have hlow : low b1 i n = low b i n := by
      unfold low
      refine sum_congr rfl (fun t ht => ?_)
      rw [hfix (i, t) (fun _ => Nat.lt_succ_of_lt (mem_filter.1 ht).2)]
    simp only [scaleBits, runX_append, ← hb1]
    rw [ih _ b1 k, hv k, hlow, low_succ b i n hn]
    simp only [mem_singleton, forall_eq]
    by_cases hk : k = i
    · cases b (i, ⟨n, hn⟩) <;> simp [hk]; ring
    · simp [hk]

theorem Impl_scaleRow (i : Fin d) (u : ZMod (2 ^ q)) (hu : 2 ∣ (u - 1).val) :
    Impl 1 (scaleRow i u) := by
  have len : ∀ (w n : ℕ) (h : n ≤ q), (scaleBits i w n h).length ≤ n * q ^ 2 := by
    intro w n
    induction n with
    | zero => intro h; simp [scaleBits]
    | succ n ih =>
      intro h
      rw [scaleBits, List.length_append, add_mul, one_mul, add_comm]
      exact Nat.add_le_add (ih _) (addConst_length _ _ _)
  refine ⟨scaleBits i (u - 1).val q le_rfl, ?_, fun b => ?_⟩
  · rw [one_mul, pow_succ']; exact len _ _ _
  funext k
  rw [scale_circuit i _ hu, scaleRow, one_add_single_mulVec, ZMod.natCast_zmod_val]
  have : low b i q = dec b i := by
    unfold low dec
    rw [filter_true_of_mem (fun t _ => t.isLt)]
  rw [this]

/-! ### Every invertible matrix over Z/2^q is built from these row operations -/

/-- Parity, defined for q ≥ 1. -/
def par (hq : q ≠ 0) : ZMod (2 ^ q) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 hq) (ZMod 2)

lemma isUnit_of_par (hq : q ≠ 0) (a : ZMod (2 ^ q)) (h : par hq a ≠ 0) : IsUnit a := by
  have hodd : ¬ 2 ∣ a.val := by
    intro hd
    apply h
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hc : Nat.Coprime a.val (2 ^ q) :=
    Nat.Coprime.pow_right _ ((Nat.prime_two.coprime_iff_not_dvd.2 hodd).symm)
  have := (ZMod.unitOfCoprime a.val hc).isUnit
  rwa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] at this

lemma even_val_of_par (hq : q ≠ 0) (a : ZMod (2 ^ q)) (h : par hq a = 0) : 2 ∣ a.val := by
  rw [← ZMod.natCast_zmod_val a, map_natCast] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

lemma Impl_scale_unit (hq : q ≠ 0) (i : Fin d) (u : ZMod (2 ^ q)) (hu : IsUnit u) :
    Impl 1 (scaleRow i u) := by
  apply Impl_scaleRow
  apply even_val_of_par hq
  have h1 : par hq u = 1 := by
    have : IsUnit (par hq u) := hu.map _
    have two : ∀ x : ZMod 2, IsUnit x → x = 1 := by
      intro x hx
      have : x ≠ 0 := hx.ne_zero
      revert this; revert x; decide
    exact two _ this
  rw [map_sub, h1, map_one, sub_self]

lemma addRow_mul_apply (i j : Fin d) (c : ZMod (2 ^ q)) (A : M d q) (a b : Fin d) :
    (addRow i j c * A) a b = A a b + if a = i then c * A j b else 0 := by
  rw [addRow, add_mul, one_mul, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h; rw [Matrix.single_mul_apply_same]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

lemma scaleRow_mul_apply (i : Fin d) (u : ZMod (2 ^ q)) (A : M d q) (a b : Fin d) :
    (scaleRow i u * A) a b = if a = i then u * A i b else A a b := by
  rw [scaleRow, add_mul, one_mul, Matrix.add_apply]
  split_ifs with h
  · subst h; rw [Matrix.single_mul_apply_same]; ring
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, add_zero]

/-- Columns with index < n already equal those of the identity. -/
def Cleared (n : ℕ) (A : M d q) : Prop :=
  ∀ a b : Fin d, b.val < n → A a b = (1 : M d q) a b

lemma exists_pivot (hq : q ≠ 0) (A : M d q) (hA : IsUnit A.det) (p : Fin d)
    (hc : Cleared p.val A) : ∃ r : Fin d, p.val ≤ r.val ∧ par hq (A r p) ≠ 0 := by
  by_contra hno
  push Not at hno
  set B : Matrix (Fin d) (Fin d) (ZMod 2) := A.map (par hq) with hB
  have hdet : B.det ≠ 0 := by
    have : B.det = par hq A.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact (hA.map (par hq)).ne_zero
  apply hdet
  -- a nonzero vector in the kernel
  let v : Fin d → ZMod 2 := fun b =>
    if b = p then 1 else if b.val < p.val then -B b p else 0
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, ?_, ?_⟩
  · intro h
    have := congrFun h p
    simp [v] at this
  · funext a
    show ∑ b, B a b * v b = 0
    have hsplit : ∀ b, B a b * v b = (if b = p then B a p else 0)
        + (if b.val < p.val then (if a = b then -B b p else 0) else 0) := by
      intro b
      by_cases hbp : b = p
      · subst hbp; simp [v]
      by_cases hlt : b.val < p.val
      · have hBab : B a b = if a = b then 1 else 0 := by
          simp only [hB, Matrix.map_apply, hc a b hlt, Matrix.one_apply]
          split_ifs <;> simp
        simp only [v, if_neg hbp, if_pos hlt, hBab]
        split_ifs <;> simp
      · have h0 : v b = 0 := by simp only [v, if_neg hbp, if_neg hlt]
        rw [h0, mul_zero, if_neg hbp, if_neg hlt, add_zero]
    simp_rw [hsplit]
    rw [sum_add_distrib, sum_ite_eq' univ p, if_pos (mem_univ _)]
    by_cases ha : a.val < p.val
    · have : ∑ b : Fin d, (if b.val < p.val then (if a = b then -B b p else 0) else 0)
          = -B a p := by
        rw [sum_eq_single a]
        · simp [ha]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [this, add_neg_cancel]
    · have h0 : B a p = 0 := hno a (by omega)
      rw [h0, zero_add]
      refine sum_eq_zero (fun b _ => ?_)
      split_ifs with h1 h2
      · subst h2; exact absurd h1 ha
      · rfl
      · rfl

lemma det_addRow {i j : Fin d} (h : i ≠ j) (c : ZMod (2 ^ q)) :
    (addRow i j c : M d q).det = 1 := Matrix.det_transvection_of_ne i j h c

lemma det_scaleRow (i : Fin d) (u : ZMod (2 ^ q)) :
    (scaleRow i u : M d q).det = u := by
  have : (scaleRow i u : M d q) = Matrix.diagonal (Function.update (fun _ => 1) i u) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i
      · subst ha; simp [scaleRow]
      · simp [scaleRow, ha, Ne.symm ha, Function.update_of_ne]
    · have : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
      simp [scaleRow, hab, Matrix.single_apply_of_ne _ _ _ _ _ this]
  rw [this, Matrix.det_diagonal, prod_update_of_mem (mem_univ i)]
  simp

/-- Clear every off-diagonal entry listed in `l` in the pivot column p. -/
lemma clear_others (p : Fin d) :
    ∀ (l : List (Fin d)), l.Nodup → p ∉ l → ∀ (A : M d q), IsUnit A.det →
    Cleared p.val A → A p p = 1 →
    ∃ E : M d q, Impl l.length E ∧
      ∃ E' : M d q, Impl l.length E' ∧ E' * (E * A) = A ∧ IsUnit (E * A).det ∧
      Cleared p.val (E * A) ∧ (E * A) p p = 1 ∧
      (∀ a ∈ l, (E * A) a p = 0) ∧ (∀ a, a ∉ l → (E * A) a p = A a p) := by
  intro l
  induction l with
  | nil =>
    intro _ _ A hA hc hp
    exact ⟨1, Impl_one, 1, Impl_one, by simp, by simpa using hA,
      by simpa using hc, by simpa using hp, by simp, by simp⟩
  | cons r l ih =>
    intro hnd hpl A hA hc hp
    rw [List.nodup_cons] at hnd
    have hrp : r ≠ p := fun e => hpl (by simp [e])
    set c := A r p with hcdef
    set T : M d q := addRow r p (-c) with hT
    have hTA : ∀ a b, (T * A) a b = A a b + if a = r then -c * A p b else 0 :=
      fun a b => addRow_mul_apply _ _ _ _ _ _
    have hdet : IsUnit (T * A).det := by
      rw [Matrix.det_mul, hT, det_addRow hrp, one_mul]; exact hA
    have hcl : Cleared p.val (T * A) := by
      intro a b hb
      have hpb : A p b = 0 := by
        rw [hc p b hb, Matrix.one_apply_ne]
        intro e; subst e; exact lt_irrefl _ hb
      rw [hTA, hpb, mul_zero]; simp [hc a b hb]
    have hpp : (T * A) p p = 1 := by
      rw [hTA, if_neg (Ne.symm hrp), add_zero, hp]
    obtain ⟨E, hE, E', hE', hback, hd2, hc2, hp2, hz, hk⟩ :=
      ih hnd.2 (fun h => hpl (List.mem_cons_of_mem _ h)) (T * A) hdet hcl hpp
    have hinv : addRow r p c * T = (1 : M d q) := by
      ext a b
      rw [hT, addRow_mul_apply]
      have hpr : p ≠ r := Ne.symm hrp
      have e1 : ∀ x y, (addRow r p (-c) : M d q) x y
          = (1 : M d q) x y + if x = r then -c * (1 : M d q) p y else 0 := by
        intro x y
        have := addRow_mul_apply r p (-c) (1 : M d q) x y
        rwa [mul_one] at this
      rw [e1, e1, if_neg hpr, add_zero]
      split_ifs <;> ring
    refine ⟨E * T, Impl_mul hE (Impl_addRow hrp _),
      addRow r p c * E', Impl_mono (Impl_mul (Impl_addRow hrp _) hE')
        (by rw [List.length_cons, add_comm]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc E, mul_assoc, hback, ← mul_assoc, hinv, one_mul]
    · rwa [mul_assoc]
    · rwa [mul_assoc]
    · rwa [mul_assoc]
    · intro a ha
      rw [mul_assoc]
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hk a hnd.1, hTA, if_pos rfl, hp, ← hcdef]; ring
      · exact hz a ha
    · intro a ha
      rw [List.mem_cons, not_or] at ha
      rw [mul_assoc, hk a ha.2, hTA, if_neg ha.1, add_zero]

/-- One elimination step: clear column p, keeping a way back. -/
lemma step (hq : q ≠ 0) (A : M d q) (hA : IsUnit A.det) (p : Fin d)
    (hc : Cleared p.val A) :
    ∃ A' : M d q, IsUnit A'.det ∧ Cleared (p.val + 1) A' ∧
      ∃ R : M d q, Impl (d + 1) R ∧ R * A' = A := by
  -- (1) make the pivot odd
  have h1 : ∃ A1 : M d q, IsUnit A1.det ∧ Cleared p.val A1 ∧ IsUnit (A1 p p) ∧
      ∃ R : M d q, Impl 1 R ∧ R * A1 = A := by
    by_cases hp : par hq (A p p) ≠ 0
    · exact ⟨A, hA, hc, isUnit_of_par hq _ hp, 1, Impl_mono Impl_one (Nat.zero_le _),
        one_mul _⟩
    push Not at hp
    obtain ⟨r, hr, hodd⟩ := exists_pivot hq A hA p hc
    have hrp : p ≠ r := by
      intro e; subst e; exact hodd hp
    refine ⟨addRow p r 1 * A, ?_, ?_, ?_, addRow p r (-1), Impl_addRow hrp _, ?_⟩
    · rw [Matrix.det_mul, det_addRow hrp, one_mul]; exact hA
    · intro a b hb
      have hrb : A r b = 0 := by
        rw [hc r b hb, Matrix.one_apply_ne]
        intro e; subst e; omega
      rw [addRow_mul_apply, hrb, mul_zero]; simp [hc a b hb]
    · apply isUnit_of_par hq
      rw [addRow_mul_apply, if_pos rfl, one_mul, map_add, hp, zero_add]
      exact hodd
    · ext a b
      rw [addRow_mul_apply, addRow_mul_apply, addRow_mul_apply]
      rw [if_neg (Ne.symm hrp)]
      split_ifs <;> ring
  obtain ⟨A1, hA1, hc1, hu, R1, hR1, e1⟩ := h1
  -- (2) scale the pivot to 1
  obtain ⟨u, hu'⟩ := hu
  set v : ZMod (2 ^ q) := ((u⁻¹ : (ZMod (2 ^ q))ˣ) : ZMod (2 ^ q)) with hv
  set A2 : M d q := scaleRow p v * A1 with hA2
  have hd2 : IsUnit A2.det := by
    rw [hA2, Matrix.det_mul, det_scaleRow]; exact (Units.isUnit _).mul hA1
  have hc2 : Cleared p.val A2 := by
    intro a b hb
    rw [hA2, scaleRow_mul_apply]
    split_ifs with h
    · subst h
      rw [hc1 a b hb, Matrix.one_apply_ne, mul_zero]
      intro e; subst e; exact lt_irrefl _ hb
    · exact hc1 a b hb
  have hp2 : A2 p p = 1 := by
    rw [hA2, scaleRow_mul_apply, if_pos rfl, ← hu', hv, Units.inv_mul]
  have e2 : scaleRow p (u : ZMod (2 ^ q)) * A2 = A1 := by
    ext a b
    by_cases h : a = p
    · subst h
      rw [scaleRow_mul_apply, if_pos rfl, hA2, scaleRow_mul_apply, if_pos rfl,
        ← mul_assoc, hv, Units.mul_inv, one_mul]
    · rw [scaleRow_mul_apply, if_neg h, hA2, scaleRow_mul_apply, if_neg h]
  -- (3) clear the rest of the column
  obtain ⟨E, _, E', hE', hback, hd3, hc3, hp3, hz, _⟩ :=
    clear_others p (univ.erase p).toList (Finset.nodup_toList _) (by simp) A2 hd2 hc2 hp2
  refine ⟨E * A2, hd3, ?_, R1 * scaleRow p (u : ZMod (2 ^ q)) * E',
    Impl_mono (Impl_mul (Impl_mul hR1 (Impl_scale_unit hq p _ u.isUnit)) hE') (by
      have := p.isLt
      rw [length_toList, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega), ?_⟩
  · intro a b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · exact hc3 a b hb
    · have : b = p := Fin.ext hb
      subst this
      by_cases ha : a = b
      · subst ha; rw [hp3, Matrix.one_apply_eq]
      · rw [hz a (by simp [ha]), Matrix.one_apply_ne ha]
  · rw [mul_assoc, hback, mul_assoc, e2, e1]

/-- Every invertible matrix over Z/2^q is implemented by an MCX circuit. -/
theorem Impl_of_isUnit_det (hq : q ≠ 0) (A : M d q) (hA : IsUnit A.det) :
    Impl (d * (d + 1)) A := by
  have main : ∀ (k n : ℕ), n + k = d → ∀ A : M d q, IsUnit A.det → Cleared n A →
      Impl (k * (d + 1)) A := by
    intro k
    induction k with
    | zero =>
      intro n hn A _ hc
      have : A = 1 := by
        ext a b; exact hc a b (by omega)
      rw [this]; exact Impl_mono Impl_one (Nat.zero_le _)
    | succ k ih =>
      intro n hn A hA hc
      have hnd : n < d := by omega
      obtain ⟨A', hA', hc', R, hR, e⟩ := step hq A hA ⟨n, hnd⟩ hc
      rw [← e]
      exact Impl_mono (Impl_mul hR (ih (n + 1) (by omega) A' hA' hc'))
        (by rw [Nat.succ_mul, add_comm])
  exact main d 0 (by omega) A hA (fun a b hb => absurd hb (Nat.not_lt_zero _))

/-- Every additive automorphism of (Z/2^q)^d is implemented by an MCX circuit. -/
theorem circuit_of_addEquiv (e : V (2 ^ q) d ≃+ V (2 ^ q) d) :
    ∃ gs : List (MCX d q), gs.length ≤ d * (d + 1) * q ^ 3 ∧
      ∀ b, dec (runX gs b) = e (dec b) := by
  by_cases hq : q = 0
  · subst hq
    haveI : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]; infer_instance
    exact ⟨[], by simp, fun b => Subsingleton.elim _ _⟩
  let f : V (2 ^ q) d →ₗ[ZMod (2 ^ q)] V (2 ^ q) d := e.toAddMonoidHom.toZModLinearMap _
  let g : V (2 ^ q) d →ₗ[ZMod (2 ^ q)] V (2 ^ q) d :=
    e.symm.toAddMonoidHom.toZModLinearMap _
  have hfg : f ∘ₗ g = LinearMap.id := by
    apply LinearMap.ext; intro x; simp [f, g]
  set A : M d q := LinearMap.toMatrix' f with hA
  have hAB : A * LinearMap.toMatrix' g = 1 := by
    rw [hA, ← LinearMap.toMatrix'_comp, hfg, LinearMap.toMatrix'_id]
  have hdet : IsUnit A.det := by
    have h := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact .of_mul_eq_one _ h
  obtain ⟨gs, len, h⟩ := Impl_of_isUnit_det hq A hdet
  refine ⟨gs, len, fun b => ?_⟩
  rw [h, hA, LinearMap.toMatrix'_mulVec]
  rfl

/-! ### Decoding is a bijection -/

lemma dec_bijective : Function.Bijective (dec : Bits d q → V (2 ^ q) d) := by
  have hcard : Fintype.card (Bits d q) = Fintype.card (V (2 ^ q) d) := by
    simp [ZMod.card, ← pow_mul, mul_comm]
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun z => ?_, hcard⟩
  refine ⟨fun x => (z x.1).val.testBit x.2.val, ?_⟩
  funext i
  have key : ∀ (n a : ℕ), a < 2 ^ n →
      ∑ t : Fin n, (if a.testBit t.val then 2 ^ (t : ℕ) else 0) = a := by
    intro n
    induction n with
    | zero => intro a ha; simp at ha ⊢; omega
    | succ n ih =>
      intro a ha
      rw [Fin.sum_univ_succ]
      have h2 : a / 2 < 2 ^ n := by rw [pow_succ] at ha; omega
      have : ∑ t : Fin n, (if a.testBit (t.succ).val then 2 ^ (t.succ : ℕ) else 0)
          = 2 * ∑ t : Fin n, (if (a / 2).testBit t.val then 2 ^ (t : ℕ) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl (fun t _ => ?_)
        rw [Fin.val_succ, Nat.testBit_succ]
        split_ifs <;> simp [pow_succ, mul_comm]
      rw [this, ih _ h2]
      simp only [Fin.val_zero, Nat.testBit_zero, pow_zero, decide_eq_true_eq]
      split_ifs <;> omega
  have h := congrArg (Nat.cast : ℕ → ZMod (2 ^ q)) (key q (z i).val (ZMod.val_lt _))
  rw [ZMod.natCast_zmod_val, Nat.cast_sum] at h
  show ∑ t : Fin q, _ = z i
  conv_rhs => rw [← h]
  refine sum_congr rfl (fun t _ => ?_)
  split_ifs <;> simp

/-! ### The Hadamard layer -/

noncomputable def hgate (a : Qubit d q) (ψ : Bits d q → ℂ) : Bits d q → ℂ :=
  fun b => ∑ v : Bool, Hg (b a) v * ψ (Function.update b a v)

noncomputable def hlayer : List (Qubit d q) → (Bits d q → ℂ) → (Bits d q → ℂ)
  | [], ψ => ψ
  | a :: l, ψ => hgate a (hlayer l ψ)

def zeroState : Bits d q → ℂ := fun b => if b = (fun _ => false) then 1 else 0

lemma hlayer_apply : ∀ (l : List (Qubit d q)), l.Nodup → ∀ b,
    hlayer l zeroState b
      = if (∀ x, x ∉ l → b x = false) then s2 ^ l.length else 0 := by
  intro l
  induction l with
  | nil =>
    intro _ b
    simp [hlayer, zeroState, funext_iff]
  | cons a l ih =>
    intro hnd b
    rw [List.nodup_cons] at hnd
    have key : ∀ v : Bool, (∀ x, x ∉ l → Function.update b a v x = false)
        ↔ (v = false ∧ ∀ x, x ∉ a :: l → b x = false) := by
      intro v
      constructor
      · intro h
        refine ⟨by simpa using h a hnd.1, fun x hx => ?_⟩
        rw [List.mem_cons, not_or] at hx
        simpa [Function.update_of_ne hx.1] using h x hx.2
      · rintro ⟨hv, h⟩ x hx
        by_cases hxa : x = a
        · subst hxa; simpa using hv
        · rw [Function.update_of_ne hxa]
          exact h x (by simp [hxa, hx])
    have hH : Hg (b a) false = s2 := by simp [Hg]
    simp only [hlayer, hgate, Fintype.sum_bool, ih hnd.2, key]
    simp only [Bool.true_eq_false, false_and, if_false, mul_zero, zero_add, true_and, hH,
      List.length_cons]
    split_ifs
    · rw [pow_succ']
    · rw [mul_zero]

/-- Apply a reversible circuit to a state: amplitudes move with the basis states. -/
def applyX : List (MCX d q) → (Bits d q → ℂ) → (Bits d q → ℂ)
  | [], ψ => ψ
  | g :: gs, ψ => applyX gs (fun b => ψ (g.act b))

lemma applyX_runX (gs : List (MCX d q)) (ψ : Bits d q → ℂ) (b : Bits d q) :
    applyX gs ψ (runX gs b) = ψ b := by
  induction gs generalizing ψ b with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyX, runX]
    rw [ih, g.act_involutive b]

lemma runX_surjective (gs : List (MCX d q)) : Function.Surjective (runX gs) := by
  induction gs with
  | nil => exact fun b => ⟨b, rfl⟩
  | cons g gs ih =>
    intro y
    obtain ⟨x, hx⟩ := ih y
    exact ⟨g.act x, by simp only [runX]; rw [g.act_involutive x, hx]⟩

/-! ### Final theorem -/

/-- Bit t of z lies below r for all such t iff z is a multiple of 2^r. -/
lemma mem_zmultiples_iff_bits (b : Bits d q) (i : Fin d) (r : ℕ) (hr : r ≤ q) :
    dec b i ∈ AddSubgroup.zmultiples (((2 ^ r : ℕ)) : ZMod (2 ^ q))
      ↔ ∀ t : Fin q, t.val < r → b (i, t) = false := by
  set S : Finset (Bits d q) :=
    univ.filter (fun b => ∀ t : Fin q, t.val < r → b (i, t) = false) with hS
  constructor
  swap
  · intro h
    unfold dec
    refine AddSubgroup.sum_mem _ (fun t _ => ?_)
    split_ifs with hb
    · have htr : r ≤ t.val := by
        by_contra hlt
        rw [h t (by omega)] at hb; cases hb
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨2 ^ (t.val - r), ?_⟩
      rw [zsmul_eq_mul]; push_cast
      rw [← pow_add]; congr 1; omega
    · exact zero_mem _
  · intro hmem t ht
    by_contra hne
    -- the lowest set bit below r survives reduction mod 2^r
    have hred : ZMod.castHom (pow_dvd_pow 2 hr) (ZMod (2 ^ r)) (dec b i) = 0 := by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
      rw [← hn, map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]
    have hlowzero : ((∑ s : Fin r,
        if b (i, Fin.castLE hr s) then 2 ^ (s : ℕ) else 0 : ℕ) : ZMod (2 ^ r)) = 0 := by
      rw [← hred]
      unfold dec
      rw [map_sum, Nat.cast_sum]
      have hsub : ∑ s : Fin r,
            (((if b (i, Fin.castLE hr s) then 2 ^ (s : ℕ) else 0 : ℕ)) : ZMod (2 ^ r))
          = ∑ x ∈ univ.map (Fin.castLEEmb hr),
              ZMod.castHom (pow_dvd_pow 2 hr) (ZMod (2 ^ r))
                (if b (i, x) then (2 : ZMod (2 ^ q)) ^ (x : ℕ) else 0) := by
        rw [sum_map]
        refine sum_congr rfl (fun s _ => ?_)
        simp only [Fin.castLEEmb_apply, Fin.val_castLE]
        split_ifs <;> simp [map_pow, map_ofNat]
      rw [hsub]
      refine sum_subset (subset_univ _) (fun x _ hx => ?_)
      have hxr : r ≤ x.val := by
        by_contra hlt
        apply hx
        exact mem_map.2 ⟨⟨x.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      split_ifs
      · rw [map_pow, map_ofNat]
        have h0 : (2 : ZMod (2 ^ r)) ^ r = 0 := two_pow_q
        rw [show (x : ℕ) = r + (x.val - r) by omega, pow_add, h0, zero_mul]
      · exact map_zero _
    -- but binary expansions below 2^r are unique
    have hinj := (dec_bijective (d := 1) (q := r)).1
    have : (fun y : Qubit 1 r => b (i, Fin.castLE hr y.2)) = (fun _ => false) := by
      apply hinj
      funext j
      rw [Nat.cast_sum] at hlowzero
      have hz : dec (fun _ : Qubit 1 r => false) j = 0 := by simp [dec]
      rw [hz, ← hlowzero]
      unfold dec
      refine sum_congr rfl (fun s _ => ?_)
      split_ifs <;> simp
    have := congrFun this (0, ⟨t.val, ht⟩)
    exact hne this

/-- MAIN THEOREM. For every q, dimension d and basis B over Z/2^q there are at most d·q
Hadamard targets `hs` (distinct qubits) and at most d(d+1)q³ MCX gates `gs`, computing an
additive automorphism of (Z/2^q)^d, such that |0…0⟩ → H on hs → gs produces exactly the
pure lattice state. -/
theorem lattice_qubit_circuit {k : ℕ} (B : Fin k → V (2 ^ q) d) :
    ∃ (hs : List (Qubit d q)) (gs : List (MCX d q)), hs.Nodup ∧
      hs.length ≤ d * q ∧ gs.length ≤ d * (d + 1) * q ^ 3 ∧
      (∃ e : V (2 ^ q) d ≃+ V (2 ^ q) d, ∀ b, dec (runX gs b) = e (dec b)) ∧
      ∀ b, applyX gs (hlayer hs zeroState) b = latticeState (L B) (dec b) := by
  classical
  obtain ⟨e, g, hg, hL⟩ := lattice_decomposition (L B)
  have hr : ∀ i, ∃ r ≤ q, g i = 2 ^ r :=
    fun i => (Nat.dvd_prime_pow Nat.prime_two).1 (hg i)
  choose r hrq hgr using hr
  obtain ⟨gs, hlen, hgs⟩ := circuit_of_addEquiv e
  set S : Finset (Qubit d q) := univ.filter (fun x => r x.1 ≤ x.2.val) with hS
  have hSlen : S.toList.length ≤ d * q := by
    rw [length_toList]
    exact le_trans (card_le_univ _) (by simp)
  refine ⟨S.toList, gs, S.nodup_toList, hSlen, hlen, ⟨e, hgs⟩, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := runX_surjective gs b
  rw [applyX_runX, hlayer_apply _ S.nodup_toList]
  set P : AddSubgroup (V (2 ^ q) d) := AddSubgroup.pi Set.univ
    (fun i => AddSubgroup.zmultiples ((g i : ℕ) : ZMod (2 ^ q))) with hP
  have hPmem : ∀ c : Bits d q, dec c ∈ P ↔ (∀ x, x ∉ S.toList → c x = false) := by
    intro c
    have : dec c ∈ P ↔ ∀ i, ∀ t : Fin q, t.val < r i → c (i, t) = false := by
      constructor
      · intro h i
        have this : dec c i ∈ AddSubgroup.zmultiples ((g i : ℕ) : ZMod (2 ^ q)) :=
          h i (Set.mem_univ i)
        rw [hgr] at this
        exact (mem_zmultiples_iff_bits c i (r i) (hrq i)).1 this
      · intro h i _
        show dec c i ∈ AddSubgroup.zmultiples ((g i : ℕ) : ZMod (2 ^ q))
        rw [hgr]
        exact (mem_zmultiples_iff_bits c i (r i) (hrq i)).2 (h i)
    rw [this]
    simp only [mem_toList, hS, mem_filter, mem_univ, true_and, not_le, Prod.forall]
  have hcardP : Nat.card P = 2 ^ S.card := by
    let E := Equiv.ofBijective _ (dec_bijective (d := d) (q := q))
    have h1 : Nat.card P = Nat.card {c : Bits d q // ∀ x, x ∉ S → c x = false} := by
      refine (Nat.card_congr (E.subtypeEquiv (fun c => ?_))).symm
      show _ ↔ dec c ∈ P
      rw [hPmem]; simp only [mem_toList]
    have h2 : {c : Bits d q // ∀ x, x ∉ S → c x = false} ≃ (S → Bool) :=
      { toFun := fun c x => c.1 x.1
        invFun := fun f => ⟨fun x => if h : x ∈ S then f ⟨x, h⟩ else false,
          fun x hx => dif_neg hx⟩
        left_inv := fun c => by
          apply Subtype.ext
          funext x
          by_cases h : x ∈ S
          · simp [h]
          · simp [h, c.2 x h]
        right_inv := fun f => by
          funext x
          simp [x.2] }
    rw [h1, Nat.card_congr h2, Nat.card_eq_fintype_card]
    simp
  have hcardL : Nat.card (L B) = 2 ^ S.card := by
    rw [hL, ← hcardP]
    exact (Nat.card_congr (e.addSubgroupMap P).toEquiv).symm
  have hmem : dec (runX gs a) ∈ L B ↔ (∀ x, x ∉ S.toList → a x = false) := by
    rw [hgs, hL, ← hPmem]
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = dec a := e.injective h
      exact this ▸ hy
    · intro h; exact ⟨_, h, rfl⟩
  have hamp : s2 ^ S.card = 1 / (Real.sqrt (Nat.card (L B)) : ℂ) := by
    have : s2 = 1 / (Real.sqrt 2 : ℂ) := by
      unfold s2
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; push_cast; rfl
    rw [this, hcardL, div_pow, one_pow]
    congr 1
    rw [← Complex.ofReal_pow]
    congr 1
    push_cast
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  unfold latticeState
  rw [length_toList]
  exact if_congr hmem.symm hamp rfl

#print axioms lattice_qubit_circuit

end LatticeQubits
