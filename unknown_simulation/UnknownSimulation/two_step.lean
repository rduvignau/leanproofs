module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Proposition 8: the two-step recurrence

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped BigOperators

namespace UnknownSimulation

/-- Proposition 8. The two-step output law determines the conditional mass at
the last possible stopping size whenever that branch has positive probability. -/
theorem two_step_recurrence {a m : ℕ} (ham : a ≤ m) (k : ℕ)
    (ρ p : ℕ → ℕ → ℝ) (ℓ : ℕ → ℕ → ℝ)
    (hmix : ρ m k = ∑ j ∈ Finset.Icc a m, ℓ m j * p j k)
    (hstop : 0 < ℓ m m) :
    p m k = (ρ m k - ∑ j ∈ Finset.Ico a m, ℓ m j * p j k) / ℓ m m := by
  rw [← Finset.insert_right_Ico ham, Finset.sum_insert (by simp)] at hmix
  apply (eq_div_iff hstop.ne').2
  linarith

end UnknownSimulation
