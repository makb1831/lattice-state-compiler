import Mathlib

/-! Project 001: foundational arithmetic for ML-KEM. All results are standard mathematics. -/

namespace Q3329

abbrev q : ℕ := 3329

theorem q_prime : Nat.Prime q := by norm_num [q]

instance : Fact (Nat.Prime q) := ⟨q_prime⟩

abbrev Fq := ZMod q

/-- Theorem 1: the remainder modulo q is below q. -/
theorem mod_q_lt (x : ℕ) : x % q < q := Nat.mod_lt x (by norm_num [q])

/-- Casting into `Fq` and taking the canonical representative is reduction mod q. -/
theorem val_natCast_q (x : ℕ) : (x : Fq).val = x % q := ZMod.val_natCast q x

/-- Theorem 2 -/
theorem fq_add_comm (a b : Fq) : a + b = b + a := add_comm a b

/-- Theorem 3 -/
theorem fq_mul_comm (a b : Fq) : a * b = b * a := mul_comm a b

/-- Theorem 4 -/
theorem fq_mul_add (a b c : Fq) : a * (b + c) = a * b + a * c := mul_add a b c

/-- `Fq` is a field: every nonzero element has an inverse. -/
theorem fq_mul_inv {a : Fq} (ha : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ ha

end Q3329
