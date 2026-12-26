import LatticeQubits

/-!
A RUNNABLE compiler: basis over Z/2^q  ->  Hadamard targets + multi-controlled-X gates,
with one correctness theorem for every input. No step uses `noncomputable` or a choice
function to build the output.

Method: pick a nonzero entry with the fewest factors of 2. It divides every other entry, so
row operations clear its column and column operations clear its row. Repeat on the
remaining rows. Only row operations change the lattice, so only they become gates.
-/

open Finset LatticeFourier LatticeGates LatticeQubits

namespace LatticeCompiler

variable {d q : ℕ}

abbrev R (q : ℕ) := ZMod (2 ^ q)

/-! ### 2-adic valuation -/

lemma val_ex (a : R q) (h : a ≠ 0) : ∃ t, ¬ 2 ^ (t + 1) ∣ a.val := by
  refine ⟨q, fun hd => h ?_⟩
  have hlt : a.val < 2 ^ (q + 1) :=
    lt_trans (ZMod.val_lt a) (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self q))
  exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt hd hlt)

/-- Number of factors of 2 (q for zero). -/
def v2 (a : R q) : ℕ := if h : a = 0 then q else Nat.find (val_ex a h)

lemma v2_dvd (a : R q) (h : a ≠ 0) : 2 ^ v2 a ∣ a.val := by
  rw [v2, dif_neg h]
  cases hn : Nat.find (val_ex a h) with
  | zero => simp
  | succ n =>
    have := Nat.find_min (val_ex a h) (m := n) (by omega)
    exact not_not.1 this

lemma v2_not_dvd (a : R q) (h : a ≠ 0) : ¬ 2 ^ (v2 a + 1) ∣ a.val := by
  rw [v2, dif_neg h]; exact Nat.find_spec (val_ex a h)

lemma v2_lt (a : R q) (h : a ≠ 0) : v2 a < q := by
  have h1 : 2 ^ v2 a ≤ a.val :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).1 h)) (v2_dvd a h)
  exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt h1 (ZMod.val_lt a))

/-- b divided by 2^v, computed on representatives. -/
def quot (v : ℕ) (b : R q) : R q := ((b.val / 2 ^ v : ℕ) : R q)

lemma pow_mul_quot (v : ℕ) (b : R q) (h : 2 ^ v ∣ b.val) :
    (2 : R q) ^ v * quot v b = b := by
  unfold quot
  have := congrArg (Nat.cast : ℕ → R q) (Nat.mul_div_cancel' h)
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  exact this

/-- If a has the fewest factors of 2, then 2^(v2 a) divides b. -/
lemma dvd_of_v2_le (a b : R q) (h : v2 a ≤ v2 b) (ha : a ≠ 0) :
    2 ^ v2 a ∣ b.val := by
  by_cases hb : b = 0
  · subst hb; simp
  · exact dvd_trans (pow_dvd_pow 2 h) (v2_dvd b hb)

lemma unit_part (a : R q) (h : a ≠ 0) : IsUnit (quot (v2 a) a) := by
  have hodd : ¬ 2 ∣ a.val / 2 ^ v2 a := by
    intro hd
    apply v2_not_dvd a h
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div (v2_dvd a h) hd
  have hc : Nat.Coprime (a.val / 2 ^ v2 a) (2 ^ q) :=
    Nat.Coprime.pow_right _ ((Nat.prime_two.coprime_iff_not_dvd.2 hodd).symm)
  have := (ZMod.unitOfCoprime _ hc).isUnit
  rwa [ZMod.coe_unitOfCoprime] at this

/-! ### Row operations -/

inductive Op (d q : ℕ) where
  | add (i j : Fin d) (c : R q) (h : i ≠ j)
  | scale (i : Fin d) (u w : R q) (h : u * w = 1)

def Op.fwd : Op d q → V (2 ^ q) d → V (2 ^ q) d
  | .add i j c _, z => Function.update z i (z i + c * z j)
  | .scale i u _ _, z => Function.update z i (u * z i)

def Op.bwd : Op d q → V (2 ^ q) d → V (2 ^ q) d
  | .add i j c _, z => Function.update z i (z i - c * z j)
  | .scale i _ w _, z => Function.update z i (w * z i)

lemma Op.bwd_fwd (o : Op d q) (z : V (2 ^ q) d) : o.bwd (o.fwd z) = z := by
  cases o with
  | add i j c h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd, Op.bwd, Function.update_of_ne h.symm]
    · simp [Op.fwd, Op.bwd, Function.update_of_ne hk]
  | scale i u w h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd, Op.bwd, ← mul_assoc, mul_comm w u, h]
    · simp [Op.fwd, Op.bwd, Function.update_of_ne hk]

lemma Op.fwd_bwd (o : Op d q) (z : V (2 ^ q) d) : o.fwd (o.bwd z) = z := by
  cases o with
  | add i j c h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd, Op.bwd, Function.update_of_ne h.symm]
    · simp [Op.fwd, Op.bwd, Function.update_of_ne hk]
  | scale i u w h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd, Op.bwd, ← mul_assoc, h]
    · simp [Op.fwd, Op.bwd, Function.update_of_ne hk]

lemma Op.fwd_add (o : Op d q) (a b : V (2 ^ q) d) : o.fwd (a + b) = o.fwd a + o.fwd b := by
  cases o with
  | add i j c h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd]; ring
    · simp [Op.fwd, Function.update_of_ne hk]
  | scale i u w h =>
    funext k
    by_cases hk : k = i
    · subst hk; simp [Op.fwd]; ring
    · simp [Op.fwd, Function.update_of_ne hk]

def Op.equiv (o : Op d q) : V (2 ^ q) d ≃+ V (2 ^ q) d :=
  { toFun := o.fwd, invFun := o.bwd, left_inv := o.bwd_fwd, right_inv := o.fwd_bwd,
    map_add' := o.fwd_add }

/-- All operations, first one applied first. -/
def total : List (Op d q) → (V (2 ^ q) d ≃+ V (2 ^ q) d)
  | [] => AddEquiv.refl _
  | o :: l => o.equiv.trans (total l)

lemma total_append (a b : List (Op d q)) (z : V (2 ^ q) d) :
    total (a ++ b) z = total b (total a z) := by
  induction a generalizing z with
  | nil => rfl
  | cons o a ih => exact ih _

/-! ### Gates for one operation (they implement the INVERSE operation) -/

def Op.gates : Op d q → List (MCX d q)
  | .add i j c _ => addBits i j (-c).val (List.finRange q)
  | .scale i _ w _ => scaleBits i (w - 1).val q le_rfl

lemma even_unit_sub_one (w : R q) (h : IsUnit w) : 2 ∣ (w - 1).val := by
  by_cases hq : q = 0
  · subst hq
    haveI : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim (w - 1) 0, ZMod.val_zero]; exact dvd_zero _
  apply even_val_of_par hq
  have two : ∀ x : ZMod 2, IsUnit x → x = 1 := by
    intro x hx
    have : x ≠ 0 := hx.ne_zero
    revert this; revert x; decide
  rw [map_sub, two _ (h.map (par hq)), map_one, sub_self]

lemma addBits_length (i j : Fin d) (w : ℕ) (l : List (Fin q)) :
    (addBits i j w l).length ≤ l.length * q ^ 2 := by
  induction l with
  | nil => simp [addBits]
  | cons t l ih =>
    rw [addBits, List.length_append, List.length_cons, add_mul, one_mul, add_comm]
    exact Nat.add_le_add ih (addConst_length _ _ _)

lemma scaleBits_length (i : Fin d) (w n : ℕ) (h : n ≤ q) :
    (scaleBits i w n h).length ≤ n * q ^ 2 := by
  induction n with
  | zero => simp [scaleBits]
  | succ n ih =>
    rw [scaleBits, List.length_append, add_mul, one_mul, add_comm]
    exact Nat.add_le_add (ih _) (addConst_length _ _ _)

lemma Op.gates_length (o : Op d q) : o.gates.length ≤ q ^ 3 := by
  cases o with
  | add i j c h =>
    have := addBits_length i j (-c).val (List.finRange q)
    rw [List.length_finRange] at this
    rwa [pow_succ']
  | scale i u w h =>
    rw [pow_succ']; exact scaleBits_length _ _ _ _

lemma Op.gates_spec (o : Op d q) (b : Bits d q) : dec (runX o.gates b) = o.bwd (dec b) := by
  cases o with
  | add i j c h =>
    funext k
    show dec (runX (addBits i j (-c).val (List.finRange q)) b) k = _
    rw [addRow_circuit h]
    have : ((List.finRange q).map (fun t =>
        if b (j, t) then (((-c).val : ℕ) : R q) * 2 ^ (t : ℕ) else 0)).sum
        = -c * dec b j := by
      rw [← Fin.sum_univ_def, ZMod.natCast_zmod_val]
      unfold dec
      rw [mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      split_ifs <;> simp
    rw [this]
    by_cases hk : k = i
    · subst hk; simp [Op.bwd, sub_eq_add_neg]
    · simp [Op.bwd, Function.update_of_ne hk, hk]
  | scale i u w h =>
    funext k
    show dec (runX (scaleBits i (w - 1).val q le_rfl) b) k = _
    have hw : IsUnit w := .of_mul_eq_one u (by rw [mul_comm]; exact h)
    rw [scale_circuit i _ (even_unit_sub_one w hw), ZMod.natCast_zmod_val]
    have : low b i q = dec b i := by
      unfold low dec
      rw [filter_true_of_mem (fun t _ => t.isLt)]
    rw [this]
    by_cases hk : k = i
    · subst hk; simp [Op.bwd]; ring
    · simp [Op.bwd, Function.update_of_ne hk, hk]

/-- Inverses in reverse order. -/
def circuitOf : List (Op d q) → List (MCX d q)
  | [] => []
  | o :: l => circuitOf l ++ o.gates

lemma circuitOf_spec (l : List (Op d q)) (b : Bits d q) :
    dec (runX (circuitOf l) b) = (total l).symm (dec b) := by
  induction l generalizing b with
  | nil => rfl
  | cons o l ih =>
    rw [circuitOf, runX_append, Op.gates_spec, ih]
    rfl

lemma circuitOf_length (l : List (Op d q)) : (circuitOf l).length ≤ l.length * q ^ 3 := by
  induction l with
  | nil => simp [circuitOf]
  | cons o l ih =>
    rw [circuitOf, List.length_append, List.length_cons, add_mul, one_mul]
    exact Nat.add_le_add ih o.gates_length

/-! ### Elimination -/

/-- A generator, stored as an array so that evaluation does not recompute closures. -/
abbrev Gen (d q : ℕ) := Vector (R q) d

def toFn (g : Gen d q) : V (2 ^ q) d := fun i => g[i]
def ofFn' (f : V (2 ^ q) d) : Gen d q := Vector.ofFn f

@[simp] lemma toFn_ofFn (f : V (2 ^ q) d) : toFn (ofFn' f) = f := by
  funext i; simp [toFn, ofFn']

def span (G : List (Gen d q)) : AddSubgroup (V (2 ^ q) d) :=
  AddSubgroup.closure {x | ∃ g ∈ G, toFn g = x}

/-- Entry (row, generator) with the fewest factors of 2, among nonzero ones. -/
def candidates (rows : List (Fin d)) (G : List (Gen d q)) : List (Fin d × Gen d q) :=
  (rows.flatMap (fun i => G.map (fun g => (i, g)))).filter
    (fun x => decide (toFn x.2 x.1 ≠ 0))

def pivot (rows : List (Fin d)) (G : List (Gen d q)) : Option (Fin d × Gen d q) :=
  (candidates rows G).argmin (fun x => v2 (toFn x.2 x.1))

/-- Row operations that clear column g outside the pivot row p. -/
def clearOps (p : Fin d) (v : ℕ) (g : V (2 ^ q) d) : List (Fin d) → List (Op d q)
  | [] => []
  | i :: l =>
    if h : i ≠ p then .add i p (-(quot v (g i))) h :: clearOps p v g l
    else clearOps p v g l

/-- Make the pivot exactly 2^v. -/
def scaleOp (p : Fin d) (a : R q) (h : a ≠ 0) : Op d q :=
  let u := quot (v2 a) a
  .scale p u⁻¹ u (by rw [mul_comm]; exact ZMod.mul_inv_of_unit u (unit_part a h))

structure Result (d q : ℕ) where
  ops : List (Op d q)
  /-- exponent r_i: row i ends up generating the multiples of 2^(r_i) -/
  exp : Fin d → ℕ

def elim : (rows : List (Fin d)) → (fuel : ℕ) → List (Gen d q) → Result d q
  | _, 0, _ => ⟨[], fun _ => q⟩
  | rows, fuel + 1, G =>
    match pivot rows G with
    | none => ⟨[], fun _ => q⟩
    | some (p, g) =>
      if h : toFn g p = 0 then ⟨[], fun _ => q⟩ else
      let v := v2 (toFn g p)
      let s := scaleOp p (toFn g p) h
      let g1 := s.fwd (toFn g)
      let ops := s :: clearOps p v g1 rows
      -- transform all generators, then clear row p with column operations
      let T := G.map (fun x => ofFn' (ops.foldl (fun z o => o.fwd z) (toFn x)))
      let gP := ofFn' (ops.foldl (fun z o => o.fwd z) (toFn g))
      let G' := T.map (fun x =>
        ofFn' (toFn x - (quot v (toFn x p)).val • toFn gP))
      let rest := elim (rows.erase p) fuel G'
      ⟨ops ++ rest.ops, Function.update rest.exp p v⟩

/-! ### Correctness of elimination -/

lemma foldl_total (l : List (Op d q)) (z : V (2 ^ q) d) :
    l.foldl (fun z o => o.fwd z) z = total l z := by
  induction l generalizing z with
  | nil => rfl
  | cons o l ih => exact ih _

/-- Operations that only use rows in S leave vectors vanishing on S unchanged,
and keep vectors supported on S supported on S. -/
def Within (S : List (Fin d)) (o : Op d q) : Prop :=
  match o with
  | .add i j _ _ => i ∈ S ∧ j ∈ S
  | .scale i _ _ _ => i ∈ S

lemma within_fix (S : List (Fin d)) (l : List (Op d q)) (hl : ∀ o ∈ l, Within S o)
    (z : V (2 ^ q) d) (hz : ∀ i ∈ S, z i = 0) : total l z = z := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have ho : o.fwd z = z := by
      have h := hl o (by simp)
      cases o with
      | add i j c hij =>
        simp only [Op.fwd, hz j h.2, mul_zero, add_zero, Function.update_eq_self]
      | scale i u w hu =>
        simp only [Op.fwd]
        rw [hz i h, mul_zero, ← hz i h, Function.update_eq_self]
    show total l (o.fwd z) = z
    rw [ho]
    exact ih (fun o ho => hl o (by simp [ho]))

lemma clearOps_within (S rows : List (Fin d)) (p : Fin d) (v : ℕ) (g : V (2 ^ q) d)
    (hp : p ∈ S) (hsub : ∀ i ∈ rows, i ∈ S) : ∀ o ∈ clearOps p v g rows, Within S o := by
  induction rows with
  | nil => simp [clearOps]
  | cons i l ih =>
    intro o ho
    have hl := ih (fun j hj => hsub j (by simp [hj]))
    rw [clearOps] at ho
    split_ifs at ho with h
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨hsub i (by simp), hp⟩
      · exact hl o ho
    · exact hl o ho

lemma clearOps_length (p : Fin d) (v : ℕ) (g : V (2 ^ q) d) (rows : List (Fin d))
    (hp : p ∈ rows) : (clearOps p v g rows).length + 1 ≤ rows.length := by
  have le : ∀ l : List (Fin d), (clearOps p v g l).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp [clearOps]
    | cons i l ih =>
      rw [clearOps]; split_ifs <;> simp <;> omega
  induction rows with
  | nil => simp at hp
  | cons i l ih =>
    rw [clearOps]
    split_ifs with h
    · have : p ∈ l := by
        rcases List.mem_cons.1 hp with e | e
        · exact absurd e.symm h
        · exact e
      have := ih this
      simp; omega
    · have := le l
      simp; omega

/-- Effect of the clearing operations: entry i (≠ p) loses quot·g_p; others unchanged. -/
lemma clearOps_apply (p : Fin d) (v : ℕ) (g : V (2 ^ q) d) :
    ∀ (rows : List (Fin d)), rows.Nodup → ∀ (z : V (2 ^ q) d) (k : Fin d),
    total (clearOps p v g rows) z k
      = z k - if k ∈ rows ∧ k ≠ p then quot v (g k) * z p else 0 := by
  intro rows
  induction rows with
  | nil => intro _ z k; simp [clearOps, total]
  | cons i l ih =>
    intro hnd z k
    rw [List.nodup_cons] at hnd
    rw [clearOps]
    by_cases hip : i ≠ p
    · rw [dif_pos hip]
      change total (clearOps p v g l) (Function.update z i
        (z i + -(quot v (g i)) * z p)) k = _
      rw [ih hnd.2]
      have hp' : Function.update z i (z i + -(quot v (g i)) * z p) p = z p :=
        Function.update_of_ne (Ne.symm hip) _ _
      rw [hp']
      by_cases hki : k = i
      · subst hki
        have h1 : ¬(k ∈ l ∧ k ≠ p) := fun h => hnd.1 h.1
        have h2 : k ∈ k :: l ∧ k ≠ p := ⟨List.mem_cons_self, hip⟩
        rw [if_neg h1, if_pos h2, Function.update_self]
        ring
      · rw [Function.update_of_ne hki]
        congr 1
        exact if_congr (by simp [hki]) rfl rfl
    · rw [dif_neg hip, ih hnd.2]
      have e : i = p := not_not.1 hip
      congr 1
      refine if_congr ?_ rfl rfl
      rw [e, List.mem_cons]
      constructor
      · intro h; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨h | h, hne⟩
        · exact absurd h hne
        · exact ⟨h, hne⟩

lemma pivot_spec (rows : List (Fin d)) (G : List (Gen d q)) (p : Fin d) (g : Gen d q)
    (h : pivot rows G = some (p, g)) :
    p ∈ rows ∧ g ∈ G ∧ toFn g p ≠ 0 ∧
      ∀ i ∈ rows, ∀ x ∈ G, toFn x i ≠ 0 → v2 (toFn g p) ≤ v2 (toFn x i) := by
  have hm : (p, g) ∈ (candidates rows G).argmin (fun x => v2 (toFn x.2 x.1)) := h
  have hmem := List.argmin_mem hm
  simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_map,
    Prod.mk.injEq, decide_eq_true_eq] at hmem
  obtain ⟨⟨i, hi, x, hx, rfl, rfl⟩, hne⟩ := hmem
  refine ⟨hi, hx, hne, fun j hj y hy hyne => ?_⟩
  have : (j, y) ∈ candidates rows G := by
    simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq, decide_eq_true_eq]
    exact ⟨⟨j, hj, y, hy, rfl, rfl⟩, hyne⟩
  exact List.le_of_mem_argmin (f := fun x : Fin d × Gen d q => v2 (toFn x.2 x.1)) this hm

lemma pivot_none (rows : List (Fin d)) (G : List (Gen d q)) (h : pivot rows G = none) :
    ∀ i ∈ rows, ∀ x ∈ G, toFn x i = 0 := by
  intro i hi x hx
  by_contra hne
  have : candidates rows G = [] := List.argmin_eq_none.1 h
  have hm : (i, x) ∈ candidates rows G := by
    simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq, decide_eq_true_eq]
    exact ⟨⟨i, hi, x, hx, rfl, rfl⟩, hne⟩
  rw [this] at hm
  simp at hm

/-- The subgroup with independent coordinates 2^(r_i). -/
def diagGroup (r : Fin d → ℕ) : AddSubgroup (V (2 ^ q) d) :=
  AddSubgroup.pi Set.univ
    (fun i => AddSubgroup.zmultiples (((2 ^ r i : ℕ)) : R q))

lemma zmultiples_two_pow_q : AddSubgroup.zmultiples (((2 ^ q : ℕ)) : R q) = ⊥ := by
  rw [ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]

lemma mem_diag (r : Fin d → ℕ) (z : V (2 ^ q) d) :
    z ∈ diagGroup r ↔ ∀ i, z i ∈ AddSubgroup.zmultiples (((2 ^ r i : ℕ)) : R q) :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

lemma span_map (e : V (2 ^ q) d ≃+ V (2 ^ q) d) (G : List (Gen d q)) :
    (span G).map e.toAddMonoidHom = span (G.map (fun x => ofFn' (e (toFn x)))) := by
  unfold span
  rw [AddMonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, by simp⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

lemma mem_span_of_mem {G : List (Gen d q)} {g : Gen d q} (h : g ∈ G) : toFn g ∈ span G :=
  AddSubgroup.subset_closure ⟨g, h, rfl⟩

/-- Column operations: span G = ⟨pivot column⟩ ⊔ span(reduced columns). -/
lemma span_split (G : List (Gen d q)) (gP : Gen d q) (hg : gP ∈ G) (c : Gen d q → ℕ) :
    span G = AddSubgroup.zmultiples (toFn gP) ⊔
      span (G.map (fun x => ofFn' (toFn x - c x • toFn gP))) := by
  apply le_antisymm
  · rw [span, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : toFn x - c x • toFn gP
        ∈ span (G.map (fun x => ofFn' (toFn x - c x • toFn gP))) := by
      have := mem_span_of_mem (G := G.map (fun x => ofFn' (toFn x - c x • toFn gP)))
        (List.mem_map.2 ⟨x, hx, rfl⟩)
      simpa using this
    have e : toFn x = c x • toFn gP + (toFn x - c x • toFn gP) := by abel
    rw [e]
    exact add_mem
      (AddSubgroup.mem_sup_left (nsmul_mem (AddSubgroup.mem_zmultiples _) _))
      (AddSubgroup.mem_sup_right h1)
  · refine sup_le ?_ ?_
    · rw [AddSubgroup.zmultiples_le]; exact mem_span_of_mem hg
    · rw [span, AddSubgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [toFn_ofFn]
      exact sub_mem (mem_span_of_mem hx) (nsmul_mem (mem_span_of_mem hg) _)

structure Good (rows : List (Fin d)) (G : List (Gen d q)) (res : Result d q) : Prop where
  within : ∀ o ∈ res.ops, Within rows o
  exp_le : ∀ i, res.exp i ≤ q
  exp_out : ∀ i, i ∉ rows → res.exp i = q
  count : 2 * res.ops.length ≤ rows.length * (rows.length + 1)
  image : (span G).map (total res.ops).toAddMonoidHom = diagGroup res.exp

lemma good_zero (rows : List (Fin d)) (G : List (Gen d q))
    (h : ∀ x ∈ G, toFn x = 0) : Good rows G ⟨[], fun _ => q⟩ := by
  refine ⟨by simp, fun _ => le_rfl, fun _ _ => rfl, by simp, ?_⟩
  have h1 : span G = ⊥ := by
    rw [eq_bot_iff, span, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp [h x hx]
  rw [h1, AddSubgroup.map_bot]
  symm
  rw [eq_bot_iff]
  intro z hz
  rw [AddSubgroup.mem_bot]
  funext i
  have := (mem_diag _ _).1 hz i
  rwa [zmultiples_two_pow_q, AddSubgroup.mem_bot] at this

theorem elim_good : ∀ (fuel : ℕ) (rows : List (Fin d)) (G : List (Gen d q)),
    rows.Nodup → rows.length ≤ fuel → (∀ x ∈ G, ∀ i, i ∉ rows → toFn x i = 0) →
    Good rows G (elim rows fuel G) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows G _ hlen hsupp
    have : rows = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    exact good_zero _ _ (fun x hx => funext (fun i => hsupp x hx i (by simp [this])))
  | succ fuel ih =>
    intro rows G hnd hlen hsupp
    rw [elim]
    split
    · rename_i hnone
      refine good_zero _ _ (fun x hx => funext (fun i => ?_))
      by_cases hi : i ∈ rows
      · exact pivot_none rows G hnone i hi x hx
      · exact hsupp x hx i hi
    rename_i p g hsome
    obtain ⟨hp, hg, hne, hmin⟩ := pivot_spec rows G p g hsome
    rw [dif_neg hne]
    dsimp only
    set a := toFn g p with ha
    set v := v2 a with hv
    set s := scaleOp p a hne with hs
    set g1 := s.fwd (toFn g) with hg1
    set ops := s :: clearOps p v g1 rows with hops
    simp only [foldl_total]
    set E := total ops with hE
    set gP : Gen d q := ofFn' (E (toFn g)) with hgP
    set T := G.map (fun x => ofFn' (E (toFn x))) with hT
    set G' := T.map (fun x => ofFn' (toFn x - (quot v (toFn x p)).val • toFn gP)) with hG'
    -- the scaled pivot equals 2^v
    have hg1p : g1 p = 2 ^ v := by
      have hu := unit_part a hne
      have h1 : g1 p = (quot v a)⁻¹ * a := by
        simp [hg1, hs, scaleOp, Op.fwd, ← ha, ← hv]
      have h2 : (2 : R q) ^ v * quot v a = a := pow_mul_quot v a (v2_dvd a hne)
      rw [h1]
      calc (quot v a)⁻¹ * a = (quot v a)⁻¹ * (2 ^ v * quot v a) := by rw [h2]
        _ = 2 ^ v * (quot v a * (quot v a)⁻¹) := by ring
        _ = 2 ^ v := by rw [ZMod.mul_inv_of_unit _ (hv ▸ hu), mul_one]
    have hwithin : ∀ o ∈ ops, Within rows o := by
      intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hp
      · exact clearOps_within rows rows p v g1 hp (fun _ h => h) o ho
    -- every entry in the chosen rows stays divisible by 2^v
    have hdiv : ∀ z ∈ span G, ∀ i ∈ rows, ∃ c : R q, z i = 2 ^ v * c := by
      intro z hz i hi
      refine AddSubgroup.closure_induction (p := fun z _ => ∃ c : R q, z i = 2 ^ v * c)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        by_cases h0 : toFn x i = 0
        · exact ⟨0, by rw [h0, mul_zero]⟩
        · refine ⟨quot v (toFn x i), (pow_mul_quot v _ ?_).symm⟩
          exact dvd_of_v2_le a _ (hmin i hi x hx h0) hne
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
        exact ⟨c1 + c2, by rw [Pi.add_apply, h1, h2, mul_add]⟩
      · rintro x _ ⟨c, h⟩
        exact ⟨-c, by rw [Pi.neg_apply, h, mul_neg]⟩
    -- E applied to the pivot column is 2^v e_p
    have hEsplit : ∀ z, E z = total (clearOps p v g1 rows) (s.fwd z) := fun z => rfl
    have hg1div : ∀ i ∈ rows, (2 : R q) ^ v * quot v (g1 i) = g1 i := by
      intro i hi
      apply pow_mul_quot
      by_cases hip : i = p
      · subst hip
        by_cases h0 : g1 i = 0
        · rw [h0]; simp
        have hq : v < q := hv ▸ v2_lt a hne
        have : (g1 i).val = 2 ^ v := by
          rw [hg1p, show (2 : R q) ^ v = ((2 ^ v : ℕ) : R q) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hq)]
        rw [this]
      · have : g1 i = toFn g i := by
          simp only [hg1, hs, scaleOp, Op.fwd]
          exact Function.update_of_ne hip _ _
        rw [this]
        by_cases h0 : toFn g i = 0
        · rw [h0]; simp
        exact dvd_of_v2_le a _ (hmin i hi g hg h0) hne
    have hEg : E (toFn g) = Pi.single p (2 ^ v) := by
      funext k
      rw [hEsplit, ← hg1, clearOps_apply p v g1 rows hnd]
      by_cases hk : k = p
      · subst hk; simp [hg1p]
      rw [Pi.single_eq_of_ne hk]
      by_cases hkr : k ∈ rows
      · rw [if_pos ⟨hkr, hk⟩, hg1p, mul_comm, hg1div k hkr, sub_self]
      · rw [if_neg (fun h => hkr h.1), sub_zero]
        have h1 : g1 k = toFn g k := by
          simp only [hg1, hs, scaleOp, Op.fwd]
          exact Function.update_of_ne hk _ _
        rw [h1]; exact hsupp g hg k hkr
    -- transformed generators: still supported on rows, divisible by 2^v
    have hsupE : ∀ x ∈ G, ∀ i, i ∉ rows → E (toFn x) i = 0 := by
      intro x hx i hi
      have hsx : s.fwd (toFn x) i = toFn x i := by
        simp only [hs, scaleOp, Op.fwd]
        exact Function.update_of_ne (fun e : i = p => hi (e ▸ hp)) _ _
      rw [hEsplit, clearOps_apply p v g1 rows hnd, if_neg (fun h => hi h.1), sub_zero, hsx]
      exact hsupp x hx i hi
    have hdivE : ∀ x ∈ G, ∃ c : R q, E (toFn x) p = 2 ^ v * c := by
      intro x hx
      obtain ⟨c, hc⟩ := hdiv _ (mem_span_of_mem hx) p hp
      refine ⟨(quot v a)⁻¹ * c, ?_⟩
      rw [hEsplit, clearOps_apply p v g1 rows hnd, if_neg (fun h => h.2 rfl), sub_zero]
      have : s.fwd (toFn x) p = (quot v a)⁻¹ * toFn x p := by
        simp [hs, scaleOp, Op.fwd, ← hv]
      rw [this, hc]; ring
    have hG'supp : ∀ y ∈ G', ∀ i, i ∉ rows.erase p → toFn y i = 0 := by
      intro y hy i hi
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      simp only [toFn_ofFn, hgP, hEg, Pi.sub_apply, Pi.smul_apply]
      by_cases hip : i = p
      · subst hip
        obtain ⟨c, hc⟩ := hdivE x hx
        have hq2 : 2 ^ v ∣ (E (toFn x) i).val := by
          rw [hc]
          have : (2 : R q) ^ v * c = ((2 ^ v * c.val : ℕ) : R q) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast]
          have hvq : v ≤ q := le_of_lt (hv ▸ v2_lt a hne)
          exact (Nat.dvd_mod_iff (pow_dvd_pow 2 hvq)).2 (dvd_mul_right _ _)
        rw [Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm,
          pow_mul_quot v _ hq2, sub_self]
      · rw [Pi.single_eq_of_ne hip, smul_zero, sub_zero]
        exact hsupE x hx i (fun h => hi ((List.Nodup.mem_erase_iff hnd).2 ⟨hip, h⟩))
    have hlen' : (rows.erase p).length ≤ fuel := by
      rw [List.length_erase_of_mem hp]; omega
    have rec' := ih (rows.erase p) G' (hnd.erase p) hlen' hG'supp
    set rest := elim (rows.erase p) fuel G' with hrest
    have hsub : ∀ i ∈ rows.erase p, i ∈ rows := fun i hi => List.mem_of_mem_erase hi
    have hpe : p ∉ rows.erase p := List.Nodup.not_mem_erase hnd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · exact hwithin o ho
      · have := rec'.within o ho
        cases o with
        | add i j c h => exact ⟨hsub _ this.1, hsub _ this.2⟩
        | scale i u w h => exact hsub _ this
    · intro i
      show Function.update rest.exp p v i ≤ q
      by_cases hi : i = p
      · subst hi; rw [Function.update_self]; exact le_of_lt (hv ▸ v2_lt a hne)
      · rw [Function.update_of_ne hi]; exact rec'.exp_le i
    · intro i hi
      show Function.update rest.exp p v i = q
      have : i ≠ p := fun e => hi (e ▸ hp)
      rw [Function.update_of_ne this]
      exact rec'.exp_out i (fun h => hi (hsub i h))
    · show 2 * (ops ++ rest.ops).length ≤ rows.length * (rows.length + 1)
      have h1 : ops.length ≤ rows.length := by
        rw [hops, List.length_cons]; exact clearOps_length p v g1 rows hp
      have h2 := rec'.count
      rw [List.length_erase_of_mem hp] at h2
      have h3 : 0 < rows.length := List.length_pos_of_mem hp
      rw [List.length_append]
      obtain ⟨n, hn⟩ : ∃ n, rows.length = n + 1 := ⟨rows.length - 1, by omega⟩
      rw [hn] at h1 h2 ⊢
      simp only [Nat.add_sub_cancel] at h2
      nlinarith
    · show (span G).map (total (ops ++ rest.ops)).toAddMonoidHom
          = diagGroup (Function.update rest.exp p v)
      have hcomp : (span G).map (total (ops ++ rest.ops)).toAddMonoidHom
          = ((span G).map E.toAddMonoidHom).map (total rest.ops).toAddMonoidHom := by
        rw [AddSubgroup.map_map]
        congr 1
        refine AddMonoidHom.ext (fun z => ?_)
        exact total_append ops rest.ops z
      have hsplit : (span G).map E.toAddMonoidHom
          = AddSubgroup.zmultiples (toFn gP) ⊔ span G' := by
        rw [span_map, ← hT]
        exact span_split T gP (List.mem_map.2 ⟨g, hg, rfl⟩)
          (fun x => (quot v (toFn x p)).val)
      have hgPfix : total rest.ops (toFn gP) = toFn gP := by
        refine within_fix (rows.erase p) rest.ops rec'.within _ (fun i hi => ?_)
        rw [hgP, toFn_ofFn, hEg, Pi.single_eq_of_ne]
        intro e; exact hpe (e ▸ hi)
      rw [hcomp, hsplit, AddSubgroup.map_sup, rec'.image, AddMonoidHom.map_zmultiples]
      have : (total rest.ops).toAddMonoidHom (toFn gP) = Pi.single p (2 ^ v) := by
        show total rest.ops (toFn gP) = _
        rw [hgPfix, hgP, toFn_ofFn, hEg]
      rw [this]
      have hrestp : rest.exp p = q := rec'.exp_out p hpe
      have hcast : (((2 ^ v : ℕ)) : R q) = 2 ^ v := by push_cast; rfl
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [AddSubgroup.zmultiples_le, mem_diag]
          intro i
          by_cases hi : i = p
          · subst hi
            rw [Function.update_self, Pi.single_eq_same, hcast]
            exact AddSubgroup.mem_zmultiples _
          · rw [Pi.single_eq_of_ne hi]; exact zero_mem _
        · intro z hz
          rw [mem_diag]
          intro i
          have hzi := (mem_diag _ _).1 hz i
          by_cases hi : i = p
          · subst hi
            rw [hrestp, zmultiples_two_pow_q, AddSubgroup.mem_bot] at hzi
            rw [hzi]; exact zero_mem _
          · rwa [Function.update_of_ne hi]
      · intro z hz
        have hz' := (mem_diag _ _).1 hz
        have hzp := hz' p
        rw [Function.update_self, hcast] at hzp
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hzp
        have e : z = Pi.single p (z p) + Function.update z p 0 := by
          funext i
          by_cases hi : i = p
          · subst hi; simp
          · simp [hi]
        rw [e]
        refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
        · refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
          rw [← Pi.single_smul, hn]
        · rw [mem_diag]
          intro i
          by_cases hi : i = p
          · subst hi; rw [Function.update_self]; exact zero_mem _
          · rw [Function.update_of_ne hi]
            have := hz' i
            rwa [Function.update_of_ne hi] at this

/-! ### The compiler -/

structure Circuit (d q : ℕ) where
  hadamards : List (Qubit d q)
  gates : List (MCX d q)

def hadList (r : Fin d → ℕ) : List (Qubit d q) :=
  ((List.finRange d) ×ˢ (List.finRange q)).filter (fun x => decide (r x.1 ≤ x.2.val))

/-- THE COMPILER. Input: k basis vectors in (Z/2^q)^d. -/
def compile {k : ℕ} (B : Fin k → V (2 ^ q) d) : Circuit d q :=
  let G := (List.finRange k).map (fun j => ofFn' (B j))
  let res := elim (List.finRange d) d G
  ⟨hadList res.exp, circuitOf res.ops⟩

lemma span_basis {k : ℕ} (B : Fin k → V (2 ^ q) d) :
    span ((List.finRange k).map (fun j => ofFn' (B j))) = L B := by
  apply le_antisymm
  · rw [span, AddSubgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
    rw [toFn_ofFn]
    exact ⟨Pi.single j 1, by simp [gen, Pi.single_apply, ite_smul]⟩
  · rintro _ ⟨c, rfl⟩
    show ∑ j, c j • B j ∈ _
    refine sum_mem (fun j _ => ?_)
    have hB : B j ∈ span ((List.finRange k).map (fun j => ofFn' (B j))) := by
      have := mem_span_of_mem (G := (List.finRange k).map (fun j => ofFn' (B j)))
        (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
      simpa using this
    have : c j • B j = (c j).val • B j := by
      funext i
      simp [ZMod.natCast_zmod_val]
    rw [this]
    exact nsmul_mem hB _

/-- CORRECTNESS, for every q, d, k and every basis:
the compiled circuit applied to |0…0⟩ is exactly the pure lattice state,
with at most d·q Hadamards and d²·q³ multi-controlled X gates. -/
theorem compile_correct {k : ℕ} (B : Fin k → V (2 ^ q) d) :
    (compile B).hadamards.Nodup ∧
    (compile B).hadamards.length ≤ d * q ∧
    (compile B).gates.length ≤ d * d * q ^ 3 ∧
    ∀ b, applyX (compile B).gates (hlayer (compile B).hadamards zeroState) b
      = latticeState (L B) (dec b) := by
  classical
  set G := (List.finRange k).map (fun j => ofFn' (B j)) with hG
  have good := elim_good d (List.finRange d) G (List.nodup_finRange d)
    (by simp) (fun _ _ i hi => absurd (List.mem_finRange i) hi)
  set res := elim (List.finRange d) d G with hres
  have hnd : (hadList (q := q) res.exp).Nodup :=
    List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange d) (List.nodup_finRange q))
  set S : Finset (Qubit d q) := (hadList (q := q) res.exp).toFinset with hS
  have hSmem : ∀ x : Qubit d q, x ∈ S ↔ res.exp x.1 ≤ x.2.val := by
    intro x
    obtain ⟨i, t⟩ := x
    simp [hS, hadList]
  have hlenS : (hadList (q := q) res.exp).length = S.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have hhad : (compile B).hadamards = hadList res.exp := rfl
  have hgat : (compile B).gates = circuitOf res.ops := rfl
  rw [hhad, hgat]
  refine ⟨hnd, ?_, ?_, fun b => ?_⟩
  · rw [hlenS]; exact le_trans (card_le_univ _) (by simp)
  · refine le_trans (circuitOf_length _) (Nat.mul_le_mul_right _ ?_)
    have h := good.count
    rw [List.length_finRange] at h
    have : d ≤ d * d := Nat.le_mul_self d
    nlinarith
  set e := (total res.ops).symm with he
  set P : AddSubgroup (V (2 ^ q) d) := diagGroup res.exp with hP
  have hL : L B = P.map e.toAddMonoidHom := by
    rw [hP, ← good.image, hG, span_basis, AddSubgroup.map_map]
    have : e.toAddMonoidHom.comp (total res.ops).toAddMonoidHom = AddMonoidHom.id _ := by
      refine AddMonoidHom.ext (fun z => ?_)
      exact (total res.ops).symm_apply_apply z
    rw [this, AddSubgroup.map_id]
  have hgs : ∀ a, dec (runX (circuitOf res.ops) a) = e (dec a) := circuitOf_spec _
  obtain ⟨a, rfl⟩ := runX_surjective (circuitOf res.ops) b
  rw [applyX_runX, hlayer_apply _ hnd]
  have hPmem : ∀ c : Bits d q, dec c ∈ P ↔ (∀ x, x ∉ hadList res.exp → c x = false) := by
    intro c
    have : dec c ∈ P ↔ ∀ i, ∀ t : Fin q, t.val < res.exp i → c (i, t) = false := by
      rw [hP, mem_diag]
      exact forall_congr' (fun i => mem_zmultiples_iff_bits c i _ (good.exp_le i))
    rw [this]
    have hm : ∀ x : Qubit d q, x ∈ hadList res.exp ↔ res.exp x.1 ≤ x.2.val := by
      intro x; rw [← List.mem_toFinset, ← hS, hSmem]
    simp only [hm, not_le, Prod.forall]
  have hcardP : Nat.card P = 2 ^ S.card := by
    let E := Equiv.ofBijective _ (dec_bijective (d := d) (q := q))
    have h1 : Nat.card P = Nat.card {c : Bits d q // ∀ x, x ∉ S → c x = false} := by
      refine (Nat.card_congr (E.subtypeEquiv (fun c => ?_))).symm
      show _ ↔ dec c ∈ P
      rw [hPmem]; simp only [hS, List.mem_toFinset]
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
  have hmem : dec (runX (circuitOf res.ops) a) ∈ L B
      ↔ (∀ x, x ∉ hadList res.exp → a x = false) := by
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
  rw [hlenS]
  exact if_congr hmem.symm hamp rfl

/-! ### Sharper resource bounds -/

/-- No gate of a controlled increment has more than q controls. -/
lemma inc_controls (i : Fin d) : ∀ (n s : ℕ) (C : Finset (Qubit d q)), C.card ≤ s + 1 →
    ∀ g ∈ inc i n s C, g.ctrl.card ≤ q := by
  intro n
  induction n with
  | zero => intro s C _ g hg; simp [inc] at hg
  | succ n ih =>
    intro s C hC g hg
    rw [inc] at hg
    split_ifs at hg with h
    swap
    · simp at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact ih _ _ (le_trans (card_insert_le _ _) (by omega)) g hg
    · unfold flipIf at hg
      split_ifs at hg with hx
      · simp at hg
      · rw [List.mem_singleton] at hg
        subst hg
        show C.card ≤ q
        omega

lemma addList_controls (i : Fin d) (C : Finset (Qubit d q)) (hC : C.card ≤ 1) (l : List ℕ) :
    ∀ g ∈ addList i C l, g.ctrl.card ≤ q := by
  induction l with
  | nil => simp [addList]
  | cons s l ih =>
    intro g hg
    rw [addList] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact inc_controls i _ _ C (by omega) g hg
    · exact ih g hg

lemma addBits_controls (i j : Fin d) (w : ℕ) (l : List (Fin q)) :
    ∀ g ∈ addBits i j w l, g.ctrl.card ≤ q := by
  induction l with
  | nil => simp [addBits]
  | cons t l ih =>
    intro g hg
    rw [addBits] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact addList_controls i _ (by simp) _ g hg
    · exact ih g hg

lemma scaleBits_controls (i : Fin d) (w n : ℕ) (h : n ≤ q) :
    ∀ g ∈ scaleBits i w n h, g.ctrl.card ≤ q := by
  induction n with
  | zero => simp [scaleBits]
  | succ n ih =>
    intro g hg
    rw [scaleBits] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact addList_controls i _ (by simp) _ g hg
    · exact ih _ g hg

lemma circuitOf_controls (l : List (Op d q)) : ∀ g ∈ circuitOf l, g.ctrl.card ≤ q := by
  induction l with
  | nil => simp [circuitOf]
  | cons o l ih =>
    intro g hg
    rw [circuitOf] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact ih g hg
    · cases o with
      | add i j c h => exact addBits_controls _ _ _ _ g hg
      | scale i u w h => exact scaleBits_controls _ _ _ _ g hg

/-- tri k = 1 + 2 + ... + k -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- tet k = tri 1 + ... + tri k -/
def tet : ℕ → ℕ
  | 0 => 0
  | k + 1 => tet k + tri (k + 1)

lemma two_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri, mul_add, ih]; ring

lemma six_tet (k : ℕ) : 6 * tet k = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 6 * tri (k + 1) = 3 * ((k + 1) * (k + 2)) := by
      have := two_tri (k + 1); nlinarith
    rw [tet, mul_add, ih, h]; ring

lemma sum_Ico_sub (t : ℕ) (h : t ≤ q) : ∑ s ∈ Ico t q, (q - s) = tri (q - t) := by
  induction hk : q - t generalizing t with
  | zero =>
    have : Ico t q = ∅ := Ico_eq_empty (by omega)
    simp [this, tri]
  | succ k ih =>
    have hlt : t < q := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt, ih (t + 1) hlt (by omega), tri, hk, add_comm]

lemma addList_length_sum (i : Fin d) (C : Finset (Qubit d q)) (l : List ℕ) :
    (addList i C l).length ≤ (l.map (fun s => q - s)).sum := by
  induction l with
  | nil => simp [addList]
  | cons s l ih =>
    rw [addList, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (inc_length _ _ _ _) ih

/-- Adding a multiple of 2^t costs at most tri (q - t) gates. -/
lemma addConst_length_tri (i : Fin d) (C : Finset (Qubit d q)) (w t : ℕ) (ht : t ≤ q) :
    (addConst i C (w * 2 ^ t)).length ≤ tri (q - t) := by
  refine le_trans (addList_length_sum _ _ _) ?_
  rw [← List.sum_toFinset _ Nat.bitIndices_nodup, ← sum_Ico_sub t ht]
  refine sum_le_sum_of_subset (fun s hs => ?_)
  rw [List.mem_toFinset] at hs
  have h1 : 2 ^ s ≤ (w * 2 ^ t) % 2 ^ q := Nat.two_pow_le_of_mem_bitIndices hs
  have h2 : (w * 2 ^ t) % 2 ^ q < 2 ^ q := Nat.mod_lt _ (by positivity)
  have hsq : s < q := (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt h1 h2)
  refine mem_Ico.2 ⟨?_, hsq⟩
  by_contra hst
  have hdvd : 2 ^ t ∣ (w * 2 ^ t) % 2 ^ q :=
    (Nat.dvd_mod_iff (pow_dvd_pow 2 ht)).2 (dvd_mul_left _ _)
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.bitIndices_two_pow_mul] at hs
  obtain ⟨a, _, ha⟩ := List.mem_map.1 hs
  omega

lemma addBits_length_sum (i j : Fin d) (w : ℕ) (l : List (Fin q)) :
    (addBits i j w l).length ≤ (l.map (fun t : Fin q => tri (q - t.val))).sum := by
  induction l with
  | nil => simp [addBits]
  | cons t l ih =>
    rw [addBits, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (addConst_length_tri _ _ _ _ (le_of_lt t.isLt)) ih

lemma sum_tri_rev (n : ℕ) : ∑ t ∈ range n, tri (n - t) = tet n := by
  induction n with
  | zero => simp [tet]
  | succ n ih =>
    rw [sum_range_succ', tet, ← ih]
    simp [Nat.succ_sub_succ]

lemma scaleBits_length_tet (i : Fin d) (w n : ℕ) (h : n ≤ q) :
    (scaleBits i w n h).length + tet (q - n) ≤ tet q := by
  induction n with
  | zero => simp [scaleBits]
  | succ n ih =>
    rw [scaleBits, List.length_append]
    have h1 := addConst_length_tri i {(i, ⟨n, h⟩)} w n (Nat.le_of_succ_le h)
    have h2 := ih (Nat.le_of_succ_le h)
    have h3 : tet (q - n) = tet (q - (n + 1)) + tri (q - n) := by
      have e : q - n = (q - (n + 1)) + 1 := by omega
      rw [e, tet]
    omega

lemma Op.gates_length_tet (o : Op d q) : o.gates.length ≤ tet q := by
  cases o with
  | add i j c h =>
    refine le_trans (addBits_length_sum _ _ _ _) (le_of_eq ?_)
    rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun t => tri (q - t)), sum_tri_rev]
  | scale i u w h =>
    exact le_trans (Nat.le_add_right _ _) (scaleBits_length_tet i _ q le_rfl)

lemma circuitOf_length_tet (l : List (Op d q)) : (circuitOf l).length ≤ l.length * tet q := by
  induction l with
  | nil => simp [circuitOf]
  | cons o l ih =>
    rw [circuitOf, List.length_append, List.length_cons, add_mul, one_mul]
    exact Nat.add_le_add ih o.gates_length_tet

/-- RESOURCE BOUNDS, for every input:
12 * (number of MCX gates) ≤ d(d+1) · q(q+1)(q+2), and every gate has at most q controls. -/
theorem compile_resources {k : ℕ} (B : Fin k → V (2 ^ q) d) :
    12 * (compile B).gates.length ≤ d * (d + 1) * (q * (q + 1) * (q + 2)) ∧
    ∀ g ∈ (compile B).gates, g.ctrl.card ≤ q := by
  have good := elim_good d (List.finRange d) ((List.finRange k).map (fun j => ofFn' (B j)))
    (List.nodup_finRange d) (by simp) (fun _ _ i hi => absurd (List.mem_finRange i) hi)
  refine ⟨?_, circuitOf_controls _⟩
  have hc := good.count
  rw [List.length_finRange] at hc
  have hg := circuitOf_length_tet (elim (List.finRange d) d
    ((List.finRange k).map (fun j => ofFn' (B j)))).ops
  have h6 := six_tet q
  show 12 * (circuitOf _).length ≤ _
  calc 12 * (circuitOf (elim (List.finRange d) d
          ((List.finRange k).map (fun j => ofFn' (B j)))).ops).length
      ≤ 12 * ((elim (List.finRange d) d
          ((List.finRange k).map (fun j => ofFn' (B j)))).ops.length * tet q) :=
        Nat.mul_le_mul_left _ hg
    _ = (2 * (elim (List.finRange d) d
          ((List.finRange k).map (fun j => ofFn' (B j)))).ops.length) * (6 * tet q) := by ring
    _ ≤ d * (d + 1) * (q * (q + 1) * (q + 2)) := by
        rw [h6]; exact Nat.mul_le_mul_right _ hc

/-- For q = 1 (bits), every gate is an X or a CNOT. -/
theorem compile_q_one {k : ℕ} (B : Fin k → V (2 ^ 1) d) :
    ∀ g ∈ (compile B).gates, g.ctrl.card ≤ 1 :=
  (compile_resources B).2

#print axioms compile_correct
#print axioms compile_resources
#print axioms compile_q_one

end LatticeCompiler
