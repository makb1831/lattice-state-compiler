import LatticeGates

/-! FINAL CHECK. Each field below is a requirement that is proved. Unproved items are
listed at the end of this file and are deliberately NOT part of the theorem. -/

open Finset LatticeFourier LatticeGates

namespace LatticeFourier

variable {m d k : ℕ} [NeZero m]

/-- The same distribution is obtained classically from random coefficients. -/
theorem classical_sampling (B : Fin k → V m d) (x : V m d) [Decidable (x ∈ L B)] :
    ((univ.filter (fun c : V m k => gen B c = x)).card : ℝ) / (m : ℝ) ^ k
      = if x ∈ L B then 1 / (Nat.card (L B) : ℝ) else 0 := by
  classical
  have same : ∀ z ∈ L B, (univ.filter (fun c : V m k => gen B c = z)).card
      = (univ.filter (fun c : V m k => gen B c = 0)).card := by
    rintro z ⟨c0, rfl⟩
    symm
    refine card_bij (fun c _ => c0 + c) ?_ ?_ ?_
    · intro c hc; simp [(mem_filter.1 hc).2]
    · intro a _ b _ h; exact add_left_cancel h
    · intro c hc
      refine ⟨c - c0, ?_, by simp⟩
      simp [(mem_filter.1 hc).2]
  split_ifs with hx
  swap
  · have : univ.filter (fun c : V m k => gen B c = x) = ∅ := by
      rw [filter_eq_empty_iff]; intro c _ h; exact hx ⟨c, h⟩
    simp [this]
  have total : Nat.card (L B) * (univ.filter (fun c : V m k => gen B c = 0)).card
      = m ^ k := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (V m k)))
      (t := univ.filter (fun z => z ∈ L B)) (f := fun c => gen B c)
      (fun c _ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]; exact ⟨c, rfl⟩)
    rw [sum_congr rfl (fun z hz => same z (mem_filter.1 hz).2), sum_const,
      smul_eq_mul] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← h]
    simp
  rw [same x hx]
  have hm : (m : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne m)
  have hL : (Nat.card (L B) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [div_eq_div_iff hm hL, one_mul, mul_comm]
  exact_mod_cast total

end LatticeFourier

namespace Scorecard

/-- Your three metrics for the 4-qubit mod-3 circuit. -/
noncomputable def P3 (b : Basis4) : ℝ := ‖circ3 zero4 b‖ ^ 2

lemma P3_eq (b : Basis4) : P3 b = if valid3 b then 1/9 else 0 := by
  unfold P3; rw [circ3_apply]; split_ifs <;> norm_num

theorem mass_is_one : ∑ b ∈ univ.filter valid3, P3 b = 1 := by
  rw [sum_congr rfl (fun b hb => by rw [P3_eq, if_pos (mem_filter.1 hb).2]), sum_const,
    show (univ.filter valid3).card = 9 by decide]
  norm_num

theorem leakage_is_zero : ∑ b ∈ univ.filter (fun b => ¬valid3 b), P3 b = 0 :=
  sum_eq_zero (fun b hb => by rw [P3_eq, if_neg (mem_filter.1 hb).2])

/-- NOTE: like `mass_is_one` and `leakage_is_zero`, this is an immediate consequence of
`P3_eq`, not an independent measurement. The sum ranges over the valid set only; together
with `leakage_is_zero` (which covers the complement) it gives the full TV distance. -/
theorem tv_distance_is_zero :
    (1/2 : ℝ) * ∑ b ∈ univ.filter valid3, |P3 b - 1/9| = 0 := by
  rw [sum_eq_zero, mul_zero]
  intro b hb
  rw [P3_eq, if_pos (mem_filter.1 hb).2]; norm_num

structure Resolved : Prop where
  /-- R1: every basis, modulus, dimension: Fourier circuit has exactly uniform output on L. -/
  fourier_distribution : ∀ (m d k : ℕ) [NeZero m] (B : Fin k → V m d) (x : V m d)
    [Decidable (x ∈ L B)], prob B x = if x ∈ L B then 1 / (Nat.card (L B) : ℝ) else 0
  /-- R2: a pure state with no helper register exists in this product-plus-permutation form. -/
  pure_state : ∀ (m d k : ℕ) [NeZero m] (B : Fin k → V m d),
    ∃ (e : V m d ≃+ V m d) (g : Fin d → ℕ), (∀ i, g i ∣ m) ∧
      permState e (productState (fun i => AddSubgroup.zmultiples ((g i : ℕ) : ZMod m)))
        = latticeState (L B)
  /-- R2b: pure AND interference-based: Fourier transform of the pure annihilator state. -/
  pure_interference : ∀ (m d k : ℕ) [NeZero m] (B : Fin k → V m d) (x : V m d),
    (Fmat m d).mulVec (latticeState (ann (L B))) x = latticeState (L B) x
  /-- R3: original mod-3 example on four qubits. -/
  mod3_gates : ∀ b, circ3 zero4 b = if valid3 b then latticeState (L B3) (pt b) else 0
  /-- R4: proper sublattice on four qubits. -/
  mod4_gates : ∀ b, circ4 zero4 b = latticeState (L B4) (pt b)
  /-- N1: the Fourier circuit's point register is not that pure state. -/
  fourier_is_mixed : ∀ (m d k : ℕ) [NeZero m] (B : Fin k → V m d) (x x' : V m d),
    x ∈ L B → x' ∈ L B → x ≠ x' →
      rho B x x' ≠ latticeState (L B) x * (starRingEnd ℂ) (latticeState (L B) x')
  /-- N2: the measurement distribution alone is classically reproducible. -/
  classical_same : ∀ (m d k : ℕ) [NeZero m] (B : Fin k → V m d) (x : V m d)
    [Decidable (x ∈ L B)],
    ((univ.filter (fun c : V m k => gen B c = x)).card : ℝ) / (m : ℝ) ^ k
      = if x ∈ L B then 1 / (Nat.card (L B) : ℝ) else 0
  /-- N3: "begin from all 16 states" can be added to any circuit. -/
  all16_free : ∀ C : QState → QState, C (HallRev uniform16) = C zero4

theorem final_check : Resolved where
  fourier_distribution := fun _ _ _ _ B x _ => prob_eq B x
  pure_state := fun _ _ _ _ B => pure_lattice_state B
  pure_interference := fun _ _ _ _ B x => fourier_annihilator_state (L B) x
  mod3_gates := circ3_correct
  mod4_gates := circ4_correct
  fourier_is_mixed := fun _ _ _ _ B _ _ h h' ne => fourier_not_pure B h h' ne
  classical_same := fun _ _ _ _ B x _ => classical_sampling B x
  all16_free := fun C => by rw [← Hall_zero]; exact all16_is_free C

/-
NOT PROVED HERE:
 * a gate-count or running-time bound for the general construction;
 * an executable Lean algorithm computing e and g (the existence proof is non-constructive);
 * decomposition of the general one-coordinate states and basis permutation into qubit gates;
 * anything about noisy hardware, lattice problem hardness, security, or quantum advantage;
 * novelty.
-/

#print axioms final_check

end Scorecard
