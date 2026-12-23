module

public import UnknownSimulation.bin1_ineq
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic

/-! # Algorithm 2 and Proposition 12: the Bin1 output law

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped BigOperators

namespace UnknownSimulation

/-- Bin1 uses one uniform integer draw, then samples from these branch masses
using local randomness. The coefficient of the size-zero term is zero. -/
noncomputable def binOneBranchMass (m j : ℕ) : ℝ :=
  (m : ℝ) * binOneMass m j - ((m - 1 : ℕ) : ℝ) * binOneMass (m - 1) j

private theorem binOneMass_sum (m n : ℕ) (hmn : m ≤ n) :
    ∑ j ∈ Finset.range (n + 1), binOneMass m j = 1 := by
  have hsubset : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.add_le_add_right hmn 1)
  have heq : ∑ j ∈ Finset.range (m + 1), binOneMass m j =
      ∑ j ∈ Finset.range (n + 1), binOneMass m j := by
    refine Finset.sum_subset hsubset ?_
    intro j _ hj
    have hjm : m < j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [binOneMass, Nat.choose_eq_zero_of_lt hjm]
  rw [← heq]
  calc
    _ = ((1 / (m : ℝ)) + (1 - 1 / (m : ℝ)))^m := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      unfold binOneMass
      ring
    _ = 1 := by simp

/-- The conditional mass at draw `m = 1` is the point mass at one, as in
Algorithm 2. -/
theorem bin_one_first_branch (j : ℕ) :
    binOneBranchMass 1 j = if j = 1 then 1 else 0 := by
  rcases j with _ | j
  · norm_num [binOneBranchMass, binOneMass]
  · rcases j with _ | j
    · norm_num [binOneBranchMass, binOneMass]
    · have h : 1 < j + 2 := by omega
      simp [binOneBranchMass, binOneMass, Nat.choose_eq_zero_of_lt h]

/-- Proposition 12's finite-law calculation. Each branch is a probability law.
Mixing the branches with the law of one uniform integer from 1 through `n`
gives the target mass. -/
theorem bin_one_law (n : ℕ) (hn : 1 ≤ n) :
    (∀ m : ℕ, 1 ≤ m → m ≤ n →
      (∀ j, 0 ≤ binOneBranchMass m j) ∧
      (∀ j > m, binOneBranchMass m j = 0) ∧
      ∑ j ∈ Finset.range (m + 1), binOneBranchMass m j = 1) ∧
    ∀ j, (∑ i ∈ Finset.range n, binOneBranchMass (i + 1) j) / (n : ℝ) = binOneMass n j := by
  constructor
  · intro m hm _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases h : m = 1
      · rw [h, bin_one_first_branch]
        split <;> norm_num
      · have hm' : 1 ≤ m - 1 := by omega
        have hmono := bin_one_mass_mono (m - 1) j hm'
        rw [show m - 1 + 1 = m by omega] at hmono
        exact sub_nonneg.mpr hmono
    · intro j hj
      have hj' : m - 1 < j := by omega
      simp [binOneBranchMass, binOneMass, Nat.choose_eq_zero_of_lt hj,
        Nat.choose_eq_zero_of_lt hj']
    · simp only [binOneBranchMass, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [binOneMass_sum m m le_rfl, binOneMass_sum (m - 1) m (Nat.sub_le _ _)]
      rw [Nat.cast_sub hm]
      push_cast
      ring
  · intro j
    simp only [binOneBranchMass, Nat.add_sub_cancel]
    rw [Finset.sum_range_sub (fun i : ℕ => (i : ℝ) * binOneMass i j) n]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp

end UnknownSimulation
