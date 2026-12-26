import Q3329Facts.Arithmetic

/-! Theorem 5: the ring R_q = F_q[X]/(X^256 + 1). -/

open Polynomial

namespace Q3329

noncomputable def Φ : Fq[X] := X ^ 256 + 1

abbrev Rq := AdjoinRoot Φ

theorem Φ_monic : Φ.Monic := by
  unfold Φ
  simpa using monic_X_pow_add_C (1 : Fq) (n := 256) (by norm_num)

theorem Φ_natDegree : Φ.natDegree = 256 := by
  unfold Φ
  rw [← C_1]; exact natDegree_X_pow_add_C

/-- The defining relation: x^256 = -1 in R_q. -/
theorem root_pow_256 : (AdjoinRoot.root Φ) ^ 256 = (-1 : Rq) := by
  have h : AdjoinRoot.mk Φ (X ^ 256 + 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
  exact eq_neg_of_add_eq_zero_left h

theorem rq_mul_comm (a b : Rq) : a * b = b * a := mul_comm a b

theorem rq_mul_add (a b c : Rq) : a * (b + c) = a * b + a * c := mul_add a b c

/-- R_q has the power basis 1, x, ..., x^255, so dimension 256 over F_q. -/
theorem rq_finrank : Module.finrank Fq Rq = 256 := by
  rw [(AdjoinRoot.powerBasis' Φ_monic).finrank, AdjoinRoot.powerBasis'_dim, Φ_natDegree]

end Q3329
