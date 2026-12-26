import LatticePure

/-! Four-qubit gate-level circuits for the two example lattices. -/

open Finset LatticeFourier

namespace LatticeGates

/-- Qubits 0,1 encode x (high bit first); qubits 2,3 encode y. -/
abbrev Basis4 := Fin 4 → Bool
abbrev QState := Basis4 → ℂ
abbrev Gate2 := Bool → Bool → ℂ

/-- Single-qubit gate `G out in` on qubit i. -/
def gate1 (G : Gate2) (i : Fin 4) (ψ : QState) : QState :=
  fun b => ∑ v : Bool, G (b i) v * ψ (Function.update b i v)

def cnot (c t : Fin 4) (ψ : QState) : QState :=
  fun b => ψ (if b c then Function.update b t (!b t) else b)

/-- Apply G to t only when control c is 0. -/
def ctrl0 (G : Gate2) (c t : Fin 4) (ψ : QState) : QState :=
  fun b => if b c then ψ b else gate1 G t ψ b

def zero4 : QState := fun b => if b = (fun _ => false) then 1 else 0

noncomputable def s2 : ℂ := (Real.sqrt (1/2) : ℂ)
noncomputable def c23 : ℂ := (Real.sqrt (2/3) : ℂ)
noncomputable def c13 : ℂ := (Real.sqrt (1/3) : ℂ)

noncomputable def Hg : Gate2 := fun o i => if o && i then -s2 else s2
/-- RY(θ) with cos(θ/2) = √(2/3). -/
noncomputable def RY : Gate2 := fun o i =>
  match o, i with
  | false, false => c23
  | false, true => -c13
  | true, false => c13
  | true, true => c23

lemma sq_sqrt_c (r : ℝ) (h : 0 ≤ r) : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

lemma s2_sq : s2 * s2 = 1/2 := by
  unfold s2; rw [sq_sqrt_c _ (by norm_num)]; norm_num

lemma c23_c13 : c23 * s2 = c13 := by
  unfold c23 s2 c13
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num

lemma c13_sq : c13 * c13 = 1/3 := by
  unfold c13; rw [sq_sqrt_c _ (by norm_num)]; norm_num

lemma Hg_unitary : Matrix.of Hg ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  have hs : (starRingEnd ℂ) s2 = s2 := Complex.conj_ofReal _
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Hg, hs, s2_sq] <;> norm_num

lemma RY_unitary : Matrix.of RY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  have h1 : (starRingEnd ℂ) c13 = c13 := Complex.conj_ofReal _
  have h2 : (starRingEnd ℂ) c23 = c23 := Complex.conj_ofReal _
  have h3 : c23 * c23 = 2/3 := by
    unfold c23; rw [sq_sqrt_c _ (by norm_num)]; norm_num
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, RY, h1, h2, h3, c13_sq, mul_comm c13] <;> norm_num

/-! ### Mod 4 lattice, basis (2,1), (0,2): three gates -/

noncomputable def circ4 (ψ : QState) : QState := cnot 3 0 (gate1 Hg 3 (gate1 Hg 2 ψ))

def bit {m : ℕ} (b : Bool) : ZMod m := if b then 1 else 0

def pt {m : ℕ} (b : Basis4) : V m 2 :=
  ![2 * bit (b 0) + bit (b 1), 2 * bit (b 2) + bit (b 3)]

def B4 : Fin 2 → V 4 2 := ![![2,1], ![0,2]]

lemma basis_eta (b : Basis4) : b = ![b 0, b 1, b 2, b 3] := by
  funext i; fin_cases i <;> rfl

lemma circ4_apply (b : Basis4) :
    circ4 zero4 b = if (b 1 = false ∧ b 0 = b 3) then 1/2 else 0 := by
  rw [basis_eta b]
  generalize b 0 = p, b 1 = q, b 2 = r, b 3 = t
  have e : ∀ a1 a2 a3 a4 : Bool, zero4 ![a1,a2,a3,a4]
      = if (a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false) then 1 else 0 := by
    intro a1 a2 a3 a4
    unfold zero4
    refine if_congr ?_ rfl rfl
    revert a1 a2 a3 a4; decide
  have u2 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (2 : Fin 4) v = ![a1,a2,v,a4] := by decide
  have u3 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (3 : Fin 4) v = ![a1,a2,a3,v] := by decide
  have u0 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (0 : Fin 4) v = ![v,a2,a3,a4] := by decide
  cases p <;> cases q <;> cases r <;> cases t <;>
    simp [circ4, cnot, gate1, Fintype.sum_bool, u0, u2, u3, e, Hg, s2_sq]

lemma inL4 (b : Basis4) : pt b ∈ L B4 ↔ (b 1 = false ∧ b 0 = b 3) := by
  unfold B4
  rw [example_mod4_mem]
  have h : ∀ b : Basis4, ((pt b : V 4 2) = ![0,0] ∨ (pt b : V 4 2) = ![0,2]
      ∨ (pt b : V 4 2) = ![2,1] ∨ (pt b : V 4 2) = ![2,3])
      ↔ (b 1 = false ∧ b 0 = b 3) := by unfold pt bit; decide
  exact h b

/-- The two-qubit-per-coordinate encoding is a bijection when m = 4. -/
lemma pt4_bijective : Function.Bijective (pt : Basis4 → V 4 2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  unfold Function.Injective pt bit; decide

lemma card_L4 : Nat.card (L B4) = 4 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let e := Equiv.ofBijective _ pt4_bijective
  have : (univ.filter (fun x => x ∈ L B4)) =
      (univ.filter (fun b : Basis4 => b 1 = false ∧ b 0 = b 3)).map e.toEmbedding := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      rw [← inL4]
      have : pt (e.symm x) = x := e.apply_symm_apply x
      rw [this]; exact hx
    · rintro ⟨b, hb, rfl⟩
      exact (inL4 b).2 hb
  rw [this, card_map]; decide

/-- THREE GATES from |0000⟩ give exactly the pure mod-4 lattice state. -/
theorem circ4_correct (b : Basis4) : circ4 zero4 b = latticeState (L B4) (pt b) := by
  classical
  rw [circ4_apply]
  unfold latticeState
  rw [card_L4]
  refine if_congr (inL4 b).symm ?_ rfl
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Your original mod 3 lattice: four gates -/

noncomputable def circ3 (ψ : QState) : QState :=
  ctrl0 Hg 2 3 (gate1 RY 2 (ctrl0 Hg 0 1 (gate1 RY 0 ψ)))

/-- Neither coordinate uses the invalid code 11. -/
def valid3 (b : Basis4) : Prop := ¬(b 0 = true ∧ b 1 = true) ∧ ¬(b 2 = true ∧ b 3 = true)

instance : DecidablePred valid3 := fun b => by unfold valid3; infer_instance

lemma circ3_apply (b : Basis4) : circ3 zero4 b = if valid3 b then 1/3 else 0 := by
  rw [basis_eta b]
  generalize b 0 = p, b 1 = q, b 2 = r, b 3 = t
  have e : ∀ a1 a2 a3 a4 : Bool, zero4 ![a1,a2,a3,a4]
      = if (a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false) then 1 else 0 := by
    intro a1 a2 a3 a4
    unfold zero4
    refine if_congr ?_ rfl rfl
    revert a1 a2 a3 a4; decide
  have u0 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (0 : Fin 4) v = ![v,a2,a3,a4] := by decide
  have u1 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (1 : Fin 4) v = ![a1,v,a3,a4] := by decide
  have u2 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (2 : Fin 4) v = ![a1,a2,v,a4] := by decide
  have u3 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (3 : Fin 4) v = ![a1,a2,a3,v] := by decide
  have k1 : s2 * c23 = c13 := by rw [mul_comm, c23_c13]
  have k2 : s2 * (c23 * c13) = 3⁻¹ := by rw [← mul_assoc, k1, c13_sq, one_div]
  cases p <;> cases q <;> cases r <;> cases t <;>
    simp [circ3, ctrl0, gate1, valid3, Fintype.sum_bool, u0, u1, u2, u3, e, Hg, RY, k1, k2,
      c13_sq]

def B3 : Fin 2 → V 3 2 := ![![2,1], ![0,1]]

lemma latticeState_B3 (x : V 3 2) : latticeState (L B3) x = 1/3 := by
  classical
  have h : L B3 = ⊤ := example_mod3_full
  unfold latticeState
  rw [h, if_pos (AddSubgroup.mem_top x), AddSubgroup.card_top]
  have : Nat.card (V 3 2) = 3 ^ 2 := by simp
  rw [this, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Valid codes correspond one-to-one with the points of (Z/3)^2. -/
lemma valid3_encodes (x : V 3 2) : ∃! b : Basis4, valid3 b ∧ pt b = x := by
  have h : ∀ x : V 3 2, ∃! b : Basis4, valid3 b ∧ (pt b : V 3 2) = x := by
    unfold ExistsUnique pt bit valid3; decide
  exact h x

/-- FOUR GATES from |0000⟩ give the pure mod-3 lattice state, and exactly zero on
all seven invalid codes. -/
theorem circ3_correct (b : Basis4) :
    circ3 zero4 b = if valid3 b then latticeState (L B3) (pt b) else 0 := by
  rw [circ3_apply, latticeState_B3]

/-! ### "Start from all 16 states" -/

noncomputable def uniform16 : QState := fun _ => 1/4

noncomputable def Hall (ψ : QState) : QState :=
  gate1 Hg 3 (gate1 Hg 2 (gate1 Hg 1 (gate1 Hg 0 ψ)))
noncomputable def HallRev (ψ : QState) : QState :=
  gate1 Hg 0 (gate1 Hg 1 (gate1 Hg 2 (gate1 Hg 3 ψ)))

lemma H_involutive (i : Fin 4) (ψ : QState) : gate1 Hg i (gate1 Hg i ψ) = ψ := by
  funext b
  have h1 : Function.update b i (b i) = b := Function.update_eq_self i b
  simp only [gate1, Fintype.sum_bool, Function.update_self, Function.update_idem]
  cases hb : b i <;> rw [hb] at h1 <;> simp [Hg, h1]
  · linear_combination (2 * ψ b) * s2_sq
  · linear_combination (2 * ψ b) * s2_sq

/-- ANY circuit C starting at |0000⟩ can be rewritten to "start from uniform on all 16".
So that requirement alone does not distinguish any mechanism. -/
theorem all16_is_free (C : QState → QState) : C (HallRev (Hall zero4)) = C zero4 := by
  unfold Hall HallRev
  simp only [H_involutive]

lemma Hall_zero : Hall zero4 = uniform16 := by
  funext b
  rw [basis_eta b]
  generalize b 0 = p, b 1 = q, b 2 = r, b 3 = t
  have e : ∀ a1 a2 a3 a4 : Bool, zero4 ![a1,a2,a3,a4]
      = if (a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false) then 1 else 0 := by
    intro a1 a2 a3 a4
    unfold zero4
    refine if_congr ?_ rfl rfl
    revert a1 a2 a3 a4; decide
  have u0 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (0 : Fin 4) v = ![v,a2,a3,a4] := by decide
  have u1 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (1 : Fin 4) v = ![a1,v,a3,a4] := by decide
  have u2 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (2 : Fin 4) v = ![a1,a2,v,a4] := by decide
  have u3 : ∀ a1 a2 a3 a4 v : Bool,
      Function.update ![a1,a2,a3,a4] (3 : Fin 4) v = ![a1,a2,a3,v] := by decide
  have h4 : s2 * (s2 * (s2 * s2)) = 1/4 := by
    rw [s2_sq, ← mul_assoc, s2_sq]; norm_num
  cases p <;> cases q <;> cases r <;> cases t <;>
    simp [Hall, uniform16, gate1, Fintype.sum_bool, u0, u1, u2, u3, e, Hg, h4]

end LatticeGates
