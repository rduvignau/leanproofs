module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Part
import Mathlib.Tactic

/-! # Corollary 7: pointwise inverse-polynomial lower bound

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

namespace UnknownSimulation

/-- A witness exponent bound of the form obtained in Theorem 6. The relation
records the bound where the partial exponent procedure returns an exponent.
Corollary 7 uses existence of these exponents from Theorem 6. -/
def WitnessBound (a : ℕ) (ρ : ℕ → ℕ → ℝ) (B : ℕ → ℕ → Part ℕ) : Prop :=
  ∀ w k, a ≤ w → 0 < ρ w k → ∃ b ∈ B w k, ∀ n, max 2 w ≤ n → 1 / (n : ℝ)^b ≤ ρ n k

/-- Corollary 7 in pointwise form. An outcome with positive mass at an eligible
size has an inverse-polynomial lower bound at all sufficiently large sizes.
The bound has multiplicative constant one. -/
theorem pointwise_polynomial_bound {a : ℕ} {ρ : ℕ → ℕ → ℝ} {B : ℕ → ℕ → Part ℕ}
    (hB : WitnessBound a ρ B) (k : ℕ) (hk : ∃ w, a ≤ w ∧ 0 < ρ w k) :
    ∃ β N : ℕ, ∀ n ≥ N, 1 / (n : ℝ)^β ≤ ρ n k := by
  obtain ⟨w, hw, hwk⟩ := hk
  obtain ⟨b, _, hbound⟩ := hB w k hw hwk
  exact ⟨b, max 2 w, hbound⟩

end UnknownSimulation
