import LatticeCompiler

/-!
Constraint version. Input: constraint rows A_1..A_k over Z/2^q.
* compileKer A prepares the uniform superposition over {x | A x = 0}.
* compileEq A x0 prepares the uniform superposition over {x | A x = rhs}, given one solution x0.
Method: the same elimination as `compile`, applied to the rows of A, but the circuit uses the
TRANSPOSED operations (duality: the solutions are the annihilator of the row span).
-/

open Finset LatticeFourier LatticeGates LatticeQubits LatticeCompiler

namespace LatticeConstraints

variable {d q : ℕ}

/-- Generic preparation lemma: H on the bits allowed by r, then the inverse operations. -/
theorem prep_correct (l : List (Op d q)) (r : Fin d → ℕ) (hr : ∀ i, r i ≤ q) (b : Bits d q) :
    applyX (circuitOf l) (hlayer (hadList (q := q) r) zeroState) b
      = latticeState ((diagGroup (q := q) r).map (total l).symm.toAddMonoidHom) (dec b) := by
  classical
  have hnd : (hadList (q := q) r).Nodup :=
    List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange d) (List.nodup_finRange q))
  set S : Finset (Qubit d q) := (hadList (q := q) r).toFinset with hS
  have hSmem : ∀ x : Qubit d q, x ∈ S ↔ r x.1 ≤ x.2.val := by
    intro x
    obtain ⟨i, t⟩ := x
    simp [hS, hadList]
  have hlenS : (hadList (q := q) r).length = S.card :=
    (List.toFinset_card_of_nodup hnd).symm
  set e := (total l).symm with he
  set P : AddSubgroup (V (2 ^ q) d) := diagGroup r with hP
  have hgs : ∀ a, dec (runX (circuitOf l) a) = e (dec a) := circuitOf_spec _
  obtain ⟨a, rfl⟩ := runX_surjective (circuitOf l) b
  rw [applyX_runX, hlayer_apply _ hnd]
  have hPmem : ∀ c : Bits d q, dec c ∈ P ↔ (∀ x, x ∉ hadList r → c x = false) := by
    intro c
    have : dec c ∈ P ↔ ∀ i, ∀ t : Fin q, t.val < r i → c (i, t) = false := by
      rw [hP, LatticeCompiler.mem_diag]
      exact forall_congr' (fun i => mem_zmultiples_iff_bits c i _ (hr i))
    rw [this]
    have hm : ∀ x : Qubit d q, x ∈ hadList r ↔ r x.1 ≤ x.2.val := by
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
  have hcardL : Nat.card (P.map e.toAddMonoidHom) = 2 ^ S.card := by
    rw [← hcardP]
    exact (Nat.card_congr (e.addSubgroupMap P).toEquiv).symm
  have hmem : dec (runX (circuitOf l) a) ∈ P.map e.toAddMonoidHom
      ↔ (∀ x, x ∉ hadList r → a x = false) := by
    rw [hgs, ← hPmem]
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = dec a := e.injective h
      exact this ▸ hy
    · intro h; exact ⟨_, h, rfl⟩
  have hamp : s2 ^ S.card = 1 / (Real.sqrt (Nat.card (P.map e.toAddMonoidHom)) : ℂ) := by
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


/-! ### Duality of row operations -/

lemma mem_ann (H : AddSubgroup (V (2 ^ q) d)) (y : V (2 ^ q) d) :
    y ∈ ann H ↔ ∀ x ∈ H, dot x y = 0 := Iff.rfl

lemma dot_add_left (x z y : V (2 ^ q) d) : dot (x + z) y = dot x y + dot z y := by
  simp [dot, add_mul, sum_add_distrib]

lemma dot_add_right (x y z : V (2 ^ q) d) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_single_left (i : Fin d) (v : R q) (y : V (2 ^ q) d) :
    dot (Pi.single i v) y = v * y i := by
  simp [dot, Pi.single_apply]

lemma dot_single_right (x : V (2 ^ q) d) (i : Fin d) (v : R q) :
    dot x (Pi.single i v) = x i * v := by
  simp [dot, Pi.single_apply]

lemma update_eq_add (x : V (2 ^ q) d) (i : Fin d) (v : R q) :
    Function.update x i v = x + Pi.single i (v - x i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk, hk]

/-- The adjoint operation, written so that its INVERSE is the transpose. -/
def _root_.LatticeCompiler.Op.dual : Op d q → Op d q
  | .add i j c h => .add j i (-c) (Ne.symm h)
  | .scale i u w h => .scale i w u (by rw [mul_comm]; exact h)

lemma Op.dot_fwd (o : Op d q) (x y : V (2 ^ q) d) : dot (o.fwd x) y = dot x (o.dual.bwd y) := by
  cases o with
  | add i j c h =>
    simp only [Op.fwd, Op.dual, Op.bwd]
    rw [update_eq_add, update_eq_add, dot_add_left, dot_add_right, dot_single_left,
      dot_single_right]
    ring
  | scale i u w h =>
    simp only [Op.fwd, Op.dual, Op.bwd]
    rw [update_eq_add, update_eq_add, dot_add_left, dot_add_right, dot_single_left,
      dot_single_right]
    ring

lemma total_dot (l : List (Op d q)) (x y : V (2 ^ q) d) :
    dot (total l x) y = dot x ((total (l.map Op.dual)).symm y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons o l ih =>
    show dot (total l (o.fwd x)) y = dot x ((o.dual.equiv.trans (total (l.map Op.dual))).symm y)
    rw [ih, AddEquiv.symm_trans_apply]
    exact Op.dot_fwd o x _

lemma ann_map_total (l : List (Op d q)) (S : AddSubgroup (V (2 ^ q) d)) :
    ann S = (ann (S.map (total l).toAddMonoidHom)).map
      (total (l.map Op.dual)).symm.toAddMonoidHom := by
  ext z
  constructor
  · intro hz
    refine ⟨total (l.map Op.dual) z, (mem_ann _ _).2 ?_, by simp⟩
    rintro _ ⟨s, hs, rfl⟩
    show dot (total l s) _ = 0
    rw [total_dot, AddEquiv.symm_apply_apply]
    exact hz s hs
  · rintro ⟨y, hy, rfl⟩
    show _ ∈ ann S
    rw [mem_ann]
    intro s hs
    show dot s ((total (l.map Op.dual)).symm y) = 0
    rw [← total_dot]
    exact hy _ ⟨s, hs, rfl⟩

lemma two_pow_mul_eq_zero (r : ℕ) (hr : r ≤ q) (y : R q) :
    (2 : R q) ^ r * y = 0 ↔ y ∈ AddSubgroup.zmultiples (((2 ^ (q - r) : ℕ)) : R q) := by
  have hsplit : 2 ^ q = 2 ^ r * 2 ^ (q - r) := by rw [← pow_add]; congr 1; omega
  constructor
  · intro h
    have h1 : ((2 ^ r * y.val : ℕ) : R q) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h1' : 2 ^ r * 2 ^ (q - r) ∣ 2 ^ r * y.val := hsplit ▸ h1
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1'
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨c, ?_⟩
    rw [← ZMod.natCast_zmod_val y, hc, zsmul_eq_mul]
    push_cast; ring
  · intro h
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have h0 : (2 : R q) ^ q = 0 := by
      have := ZMod.natCast_self (2 ^ q); push_cast at this; exact this
    rw [zsmul_eq_mul]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hr, h0, mul_zero]

lemma ann_diag (r : Fin d → ℕ) (hr : ∀ i, r i ≤ q) :
    ann (diagGroup (q := q) r) = diagGroup (fun i => q - r i) := by
  ext y
  rw [mem_ann, LatticeCompiler.mem_diag]
  constructor
  · intro h i
    have hmem : Pi.single i (((2 ^ r i : ℕ)) : R q) ∈ diagGroup (q := q) r := by
      rw [LatticeCompiler.mem_diag]
      intro j
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact AddSubgroup.mem_zmultiples _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
    have := h _ hmem
    rw [dot_single_left] at this
    push_cast at this
    exact (two_pow_mul_eq_zero _ (hr i) _).1 this
  · intro h x hx
    rw [LatticeCompiler.mem_diag] at hx
    unfold dot
    refine sum_eq_zero (fun i _ => ?_)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hx i)
    have h2 := (two_pow_mul_eq_zero _ (hr i) (y i)).2 (h i)
    rw [← hn, zsmul_eq_mul, mul_assoc]
    push_cast
    rw [h2, mul_zero]

lemma mem_ann_L {k : ℕ} (A : Fin k → V (2 ^ q) d) (x : V (2 ^ q) d) :
    x ∈ ann (L A) ↔ ∀ i, dot (A i) x = 0 := by
  rw [ann_eq_ker, AddMonoidHom.mem_ker, funext_iff]
  rfl

/-! ### Resource lemmas -/

/-- The Hadamard layer touches at most `d * q` qubits. Same argument as in `compile_correct`. -/
lemma hadList_length_le (r : Fin d → ℕ) : (hadList (q := q) r).length ≤ d * q := by
  classical
  have hnd : (hadList (q := q) r).Nodup :=
    List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange d) (List.nodup_finRange q))
  rw [← List.toFinset_card_of_nodup hnd]
  exact le_trans (card_le_univ _) (by simp)

/-! ### The constraint compilers -/

/-- Solutions of A x = 0. -/
def compileKer {k : ℕ} (A : Fin k → V (2 ^ q) d) : Circuit d q :=
  let G := (List.finRange k).map (fun j => ofFn' (A j))
  let res := elim (List.finRange d) d G
  ⟨hadList (fun i => q - res.exp i), circuitOf (res.ops.map Op.dual)⟩

theorem compileKer_correct {k : ℕ} (A : Fin k → V (2 ^ q) d) :
    (compileKer A).hadamards.Nodup ∧
    (compileKer A).hadamards.length ≤ d * q ∧
    12 * (compileKer A).gates.length ≤ d * (d + 1) * (q * (q + 1) * (q + 2)) ∧
    (∀ g ∈ (compileKer A).gates, g.ctrl.card ≤ q) ∧
    ∀ b, applyX (compileKer A).gates (hlayer (compileKer A).hadamards zeroState) b
      = latticeState (ann (L A)) (dec b) := by
  classical
  set G := (List.finRange k).map (fun j => ofFn' (A j)) with hG
  have good := elim_good d (List.finRange d) G (List.nodup_finRange d)
    (by simp) (fun _ _ i hi => absurd (List.mem_finRange i) hi)
  set res := elim (List.finRange d) d G with hres
  refine ⟨List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange d)
    (List.nodup_finRange q)),
    (by show (hadList (q := q) (fun i => q - res.exp i)).length ≤ d * q
        exact hadList_length_le _),
    ?_, circuitOf_controls _, fun b => ?_⟩
  · have hc := good.count
    rw [List.length_finRange] at hc
    have hg := circuitOf_length_tet (res.ops.map Op.dual)
    rw [List.length_map] at hg
    have h6 := six_tet q
    show 12 * (circuitOf (res.ops.map Op.dual)).length ≤ _
    calc 12 * (circuitOf (res.ops.map Op.dual)).length ≤ 12 * (res.ops.length * tet q) :=
          Nat.mul_le_mul_left _ hg
      _ = (2 * res.ops.length) * (6 * tet q) := by ring
      _ ≤ d * (d + 1) * (q * (q + 1) * (q + 2)) := by
          rw [h6]; exact Nat.mul_le_mul_right _ hc
  · have hT : ann (L A) = (diagGroup (q := q) (fun i => q - res.exp i)).map
        (total (res.ops.map Op.dual)).symm.toAddMonoidHom := by
      rw [← span_basis A, ← hG, ann_map_total res.ops, good.image, ann_diag _ good.exp_le]
    rw [hT]
    exact prep_correct _ _ (fun i => Nat.sub_le _ _) b

/-! ### Shifting: solutions of A x = rhs -/

def shiftGates (x0 : V (2 ^ q) d) : List (MCX d q) :=
  (List.finRange d).flatMap (fun i => addConst i ∅ (x0 i).val)

lemma shift_list (x0 : V (2 ^ q) d) : ∀ (l : List (Fin d)), l.Nodup → ∀ b,
    dec (runX (l.flatMap (fun i => addConst i ∅ (x0 i).val)) b)
      = dec b + fun j => if j ∈ l then x0 j else 0 := by
  intro l
  induction l with
  | nil => intro _ b; funext j; simp [runX]
  | cons i l ih =>
    intro hnd b
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, runX_append, ih hnd.2]
    have h1 := (addConst_spec i (∅ : Finset (Qubit d q)) 0 (x0 i).val
      (by intro c hc; simp at hc) (by intro s _; exact Nat.zero_le _) b).1
    funext j
    rw [Pi.add_apply, h1 j, Pi.add_apply, ZMod.natCast_zmod_val]
    by_cases hj : j = i
    · subst hj; simp [hnd.1]
    · simp [hj]

lemma shift_spec (x0 : V (2 ^ q) d) (b : Bits d q) :
    dec (runX (shiftGates x0) b) = dec b + x0 := by
  rw [shiftGates, shift_list x0 _ (List.nodup_finRange d)]
  funext j; simp

/-- Each coordinate's constant addition costs at most `tri q` gates, so the whole shift
costs at most `d * tri q`. -/
lemma shiftList_length (x0 : V (2 ^ q) d) : ∀ l : List (Fin d),
    (l.flatMap (fun i => addConst i (∅ : Finset (Qubit d q)) (x0 i).val)).length
      ≤ l.length * tri q := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    have hhead : (addConst i (∅ : Finset (Qubit d q)) (x0 i).val).length ≤ tri q := by
      simpa only [pow_zero, mul_one, Nat.sub_zero] using
        addConst_length_tri i ∅ (x0 i).val 0 (Nat.zero_le q)
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have hr : (l.length + 1) * tri q = tri q + l.length * tri q := by ring
    rw [hr]
    exact Nat.add_le_add hhead ih

lemma shiftGates_length (x0 : V (2 ^ q) d) : (shiftGates x0).length ≤ d * tri q := by
  rw [shiftGates]
  simpa only [List.length_finRange] using shiftList_length x0 (List.finRange d)

/-- Every gate of a constant addition with at most one external control has ≤ q controls. -/
lemma addConst_controls (i : Fin d) (C : Finset (Qubit d q)) (hC : C.card ≤ 1) (c : ℕ) :
    ∀ g ∈ addConst i C c, g.ctrl.card ≤ q := by
  intro g hg
  exact addList_controls i C hC ((c % 2 ^ q).bitIndices) g hg

lemma shiftGates_controls (x0 : V (2 ^ q) d) :
    ∀ g ∈ shiftGates x0, g.ctrl.card ≤ q := by
  intro g hg
  rw [shiftGates, List.mem_flatMap] at hg
  obtain ⟨i, _, hg⟩ := hg
  exact addConst_controls i ∅ (by simp) _ g hg

/-- Solutions of A x = rhs, given one solution x0. -/
def compileEq {k : ℕ} (A : Fin k → V (2 ^ q) d) (x0 : V (2 ^ q) d) : Circuit d q :=
  ⟨(compileKer A).hadamards, (compileKer A).gates ++ shiftGates x0⟩

theorem compileEq_correct {k : ℕ} (A : Fin k → V (2 ^ q) d) (rhs : Fin k → R q)
    (x0 : V (2 ^ q) d) (hx0 : ∀ i, dot (A i) x0 = rhs i) (b : Bits d q) :
    applyX (compileEq A x0).gates (hlayer (compileEq A x0).hadamards zeroState) b
      = if (∀ i, dot (A i) (dec b) = rhs i) then
          1 / (Real.sqrt (Nat.card {x : V (2 ^ q) d // ∀ i, dot (A i) x = rhs i}) : ℂ)
        else 0 := by
  classical
  have hK := (compileKer_correct A).2.2.2.2
  have hcard : Nat.card {x : V (2 ^ q) d // ∀ i, dot (A i) x = rhs i} = Nat.card (ann (L A)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x0, ?_⟩
        invFun := fun z => ⟨z.1 + x0, ?_⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp) }
    · rw [mem_ann_L]; intro i
      have e : x.1 = (x.1 - x0) + x0 := by abel
      have := x.2 i
      rw [e, dot_add_right, hx0] at this
      linear_combination this
    · intro i
      rw [dot_add_right, hx0, (mem_ann_L A _).1 z.2 i, zero_add]
  obtain ⟨a, rfl⟩ := runX_surjective ((compileEq A x0).gates) b
  have e1 : applyX (compileEq A x0).gates (hlayer (compileEq A x0).hadamards zeroState)
      (runX (compileEq A x0).gates a)
      = latticeState (ann (L A)) (dec (runX (compileKer A).gates a)) := by
    rw [applyX_runX, ← hK, applyX_runX]
    rfl
  have e2 : dec (runX (compileEq A x0).gates a) = dec (runX (compileKer A).gates a) + x0 := by
    show dec (runX ((compileKer A).gates ++ shiftGates x0) a) = _
    rw [runX_append, shift_spec]
  rw [e1, e2]
  set z := dec (runX (compileKer A).gates a)
  have hc : (∀ i, dot (A i) (z + x0) = rhs i) ↔ z ∈ ann (L A) := by
    rw [mem_ann_L]
    refine forall_congr' (fun i => ?_)
    rw [dot_add_right, hx0]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h, zero_add]
  unfold latticeState
  exact if_congr hc.symm (by rw [hcard]) rfl

/-- Resource bounds for `compileEq`: it is `compileKer` plus the shift, so it inherits the
Hadamard layer unchanged and pays at most `d * tri q` extra gates. -/
theorem compileEq_resources {k : ℕ} (A : Fin k → V (2 ^ q) d) (x0 : V (2 ^ q) d) :
    (compileEq A x0).hadamards.Nodup ∧
    (compileEq A x0).hadamards.length ≤ d * q ∧
    (compileEq A x0).gates.length ≤ (compileKer A).gates.length + d * tri q ∧
    (∀ g ∈ (compileEq A x0).gates, g.ctrl.card ≤ q) := by
  refine ⟨(compileKer_correct A).1, (compileKer_correct A).2.1, ?_, ?_⟩
  · show ((compileKer A).gates ++ shiftGates x0).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add_left (shiftGates_length x0) _
  · intro g hg
    have hg' : g ∈ (compileKer A).gates ++ shiftGates x0 := hg
    rcases List.mem_append.1 hg' with h | h
    · exact (compileKer_correct A).2.2.2.1 g h
    · exact shiftGates_controls x0 g h

end LatticeConstraints
