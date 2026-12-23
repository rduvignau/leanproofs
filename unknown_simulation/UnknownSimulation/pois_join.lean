module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-! # Section 4.1: discrepancy caused by Poisson join updates

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace UnknownSimulation

/-- The Poisson count of positive rate `k` can exceed `n`. Its probability of
no recipients remains greater after capping the count at `n` than under the
exact independent-inclusion law. -/
theorem poisson_join_discrepancy (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (poissonMeasure (k : ℝ≥0)).real {n + 1} ∧
    (1 - (k : ℝ) / n)^n <
      ((poissonMeasure (k : ℝ≥0)).map (fun c => min c n)).real {0} := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  refine ⟨poissonMeasure_real_singleton_pos _ (by exact_mod_cast (show 0 < k by omega)), ?_⟩
  have hpre : (fun c : ℕ => min c n) ⁻¹' ({0} : Set ℕ) = {0} := by
    ext c
    simp [hn.ne']
  rw [MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_singleton _), hpre,
    poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_natCast]
  have hbase : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr ((div_le_one hnR).2 hknR)
  have hstrict : 1 - (k : ℝ) / n < Real.exp (-(k : ℝ) / n) := by
    simpa [sub_eq_add_neg, add_comm, neg_div] using
      Real.add_one_lt_exp (ne_of_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hkR) hnR))
  calc
    _ < Real.exp (-(k : ℝ) / n)^n := pow_lt_pow_left₀ hstrict hbase (Nat.ne_of_gt hn)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

end UnknownSimulation
