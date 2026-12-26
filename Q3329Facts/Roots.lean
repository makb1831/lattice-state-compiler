import Q3329Facts.Ring

/-! Roots of unity used by the ML-KEM NTT, and the factorisation of X^256 + 1. -/

open Polynomial

namespace Q3329

def ζ : Fq := 17

theorem zeta_pow_128 : ζ ^ 128 = -1 := by
  unfold ζ; decide

theorem zeta_pow_256 : ζ ^ 256 = 1 := by
  rw [show (256 : ℕ) = 128 * 2 from rfl, pow_mul, zeta_pow_128]; ring

theorem zeta_primitive : IsPrimitiveRoot ζ 256 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have h : orderOf ζ = 2 ^ (7 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [show (2 : ℕ) ^ 7 = 128 from rfl, zeta_pow_128]; decide
    · exact zeta_pow_256
  simpa using h

/-- No x in F_q satisfies x^256 = -1.
    Hence there is no primitive 512th root of unity. -/
theorem no_pow_256_eq_neg_one (x : Fq) : x ^ 256 ≠ -1 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at h
    exact absurd h (by decide)
  have hf : x ^ 3328 = 1 := ZMod.pow_card_sub_one_eq_one hx
  rw [show (3328 : ℕ) = 256 * 13 from rfl, pow_mul, h] at hf
  rw [Odd.neg_one_pow (by decide)] at hf
  exact absurd hf (by decide)

/-- Consequently X^256 + 1 has no root in F_q. -/
theorem Φ_no_root (x : Fq) : ¬ Φ.IsRoot x := by
  intro h
  simp only [Φ, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at h
  exact no_pow_256_eq_neg_one x (eq_neg_of_add_eq_zero_left h)

/-- X^256 + 1 splits into 128 quadratics X^2 - ζ^(2i+1) over F_q. -/
theorem Φ_factorization :
    Φ = ∏ i ∈ Finset.range 128, (X ^ 2 - C (ζ ^ (2 * i + 1))) := by
  have hω : IsPrimitiveRoot (ζ ^ 2) 128 :=
    zeta_primitive.pow (by norm_num) (by norm_num)
  have h := X_pow_sub_C_eq_prod hω (by norm_num : 0 < 128) zeta_pow_128
  have h2 := congrArg (fun p : Fq[X] => p.comp (X ^ 2)) h
  simp only [sub_comp, pow_comp, X_comp, C_comp, prod_comp] at h2
  rw [← pow_mul, C_neg, C_1, sub_neg_eq_add] at h2
  unfold Φ
  rw [show (256 : ℕ) = 2 * 128 from rfl, h2]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_mul, ← pow_succ]

/-- Φ is reducible, so R_q is not a field. -/
theorem Φ_not_irreducible : ¬ Irreducible Φ := by
  intro hirr
  have hdvd : (X ^ 2 - C (ζ ^ (2 * 0 + 1))) ∣ Φ := by
    rw [Φ_factorization]
    exact Finset.dvd_prod_of_mem (fun i => X ^ 2 - C (ζ ^ (2 * i + 1)))
      (Finset.mem_range.mpr (by norm_num : 0 < 128))
  have hdeg : (X ^ 2 - C (ζ ^ (2 * 0 + 1)) : Fq[X]).natDegree = 2 :=
    natDegree_X_pow_sub_C _
  obtain ⟨g, hg⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hg0 := natDegree_eq_zero_of_isUnit hu
    have hne : g ≠ 0 := hu.ne_zero
    have hfne : (X ^ 2 - C (ζ ^ (2 * 0 + 1)) : Fq[X]) ≠ 0 := by
      intro h0; rw [h0] at hdeg; simp at hdeg
    have := congrArg natDegree hg
    rw [Φ_natDegree, natDegree_mul hfne hne, hdeg, hg0] at this
    omega

end Q3329
