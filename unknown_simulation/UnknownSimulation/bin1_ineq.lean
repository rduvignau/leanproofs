module

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic

/-! # Lemma 11: the neighboring binomial mass inequality

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped BigOperators

namespace UnknownSimulation

/-- The probability of count `j` in the binomial law with `m` trials and
success probability `1/m`. -/
noncomputable def binOneMass (m j : ℕ) : ℝ :=
  (m.choose j : ℝ) * (1 / (m : ℝ))^j * (1 - 1 / (m : ℝ))^(m - j)

/-- The neighboring-mass inequality of Lemma 11. Bernoulli's inequality
bounds the factor introduced by increasing the binomial size by one. -/
theorem bin_one_mass_mono (r j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * binOneMass r j ≤ ((r + 1 : ℕ) : ℝ) * binOneMass (r + 1) j := by
  let x : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
  let y : ℝ := 1 / (r : ℝ)
  let a : ℝ := 1 - x
  let b : ℝ := 1 - y
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hry : (0 : ℝ) < r := by positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy1 : y ≤ 1 := (div_le_one hry).2 hrR
  have hxy : x ≤ y := one_div_le_one_div_of_le hry (by exact_mod_cast Nat.le_succ r)
  have hb : 0 ≤ b := sub_nonneg.mpr hy1
  have hba : b ≤ a := sub_le_sub_left hxy 1
  have ha : 0 ≤ a := hb.trans hba
  by_cases hj : j ≤ r
  · have hchoose : (r.choose j : ℝ) =
        ((r + 1).choose j : ℝ) * (1 - (j : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      have hh := Nat.choose_mul_succ_eq r j
      have hc : (r.choose j : ℝ) * ((r + 1 : ℕ) : ℝ) =
          ((r + 1).choose j : ℝ) * ((r + 1 - j : ℕ) : ℝ) := by exact_mod_cast hh
      rw [Nat.cast_sub (hj.trans (Nat.le_succ _))] at hc
      field_simp
      linarith
    have hbern : 1 - (j : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ a^j := by
      have h := one_add_mul_le_pow (a := -x) (by linarith [hxy.trans hy1]) j
      simpa only [a, x, sub_eq_add_neg, mul_neg, div_eq_mul_inv, one_mul] using h
    have hax : a * y = x := by
      dsimp [a, x, y]
      push_cast
      field_simp
      ring
    have hra : ((r + 1 : ℕ) : ℝ) * a = (r : ℝ) := by
      dsimp [a, x]
      push_cast
      field_simp
      ring
    have hjexp : r + 1 - j = (r - j) + 1 := by omega
    calc
      _ = (r : ℝ) * ((r.choose j : ℝ) * y^j * b^(r-j)) := rfl
      _ ≤ (r : ℝ) * ((r.choose j : ℝ) * y^j * a^(r-j)) := by
        gcongr
      _ ≤ (r : ℝ) * (((r + 1).choose j : ℝ) * a^j * y^j * a^(r-j)) := by
        rw [hchoose]
        gcongr
      _ = ((r + 1 : ℕ) : ℝ) * (((r + 1).choose j : ℝ) * x^j * a^(r+1-j)) := by
        rw [hjexp, pow_succ, ← hax, mul_pow, ← hra]
        ring
      _ = _ := rfl
  · have hzero : binOneMass r j = 0 := by
      simp [binOneMass, Nat.choose_eq_zero_of_lt (by omega : r < j)]
    rw [hzero, mul_zero]
    unfold binOneMass
    change 0 ≤ ((r+1 : ℕ) : ℝ) * (((r+1).choose j : ℝ) * x^j * a^(r+1-j))
    positivity

end UnknownSimulation
