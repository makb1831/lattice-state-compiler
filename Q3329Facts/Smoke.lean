import Mathlib.Tactic

/-- Minimal check that Lean and Mathlib work. -/
theorem smoke_test (a b : ℕ) : a + b = b + a := Nat.add_comm a b
