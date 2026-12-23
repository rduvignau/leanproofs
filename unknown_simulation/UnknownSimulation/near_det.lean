module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Example 2: the nearly deterministic family

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped BigOperators

namespace UnknownSimulation

/-- Rational point masses in Example 2. At size `n`, the label `n` gets the
remaining mass after assigning `1/n^2` to each label from `1` to `n-1`. -/
def nearDetMass (n i : ℕ) : ℚ :=
  if i = n then 1 - ((n : ℚ) - 1) / (n : ℚ)^2
  else if 1 ≤ i ∧ i < n then 1 / (n : ℚ)^2 else 0

/-- An exact numerator and denominator for the Example 2 point mass, encoded
as natural numbers. The denominator is positive at every eligible size. -/
def nearDetFraction (input : ℕ × ℕ) : ℕ × ℕ :=
  let (n, i) := input
  (if i = n then n * n - (n - 1) else if 1 ≤ i ∧ i < n then 1 else 0, n * n)

/-- Example 2's rational masses have a primitive-recursive exact representation. -/
theorem nearDet_fraction_primrec : Primrec nearDetFraction := by
  let square : ℕ × ℕ → ℕ := fun p => p.1 * p.1
  have hs : Primrec square := Primrec.nat_mul.comp Primrec.fst Primrec.fst
  have hdiag : PrimrecPred (fun p : ℕ × ℕ => p.2 = p.1) :=
    Primrec.eq.comp Primrec.snd Primrec.fst
  have hinterior : PrimrecPred (fun p : ℕ × ℕ => 1 ≤ p.2 ∧ p.2 < p.1) :=
    (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd).and
      (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
  exact (Primrec.ite hdiag
    (Primrec.nat_sub.comp hs (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
    (Primrec.ite hinterior (Primrec.const 1) (Primrec.const 0))).pair hs

/-- The representation computes the prescribed mass exactly for positive sizes. -/
theorem nearDet_fraction_exact (n i : ℕ) (hn : 1 ≤ n) :
    0 < (nearDetFraction (n, i)).2 ∧
    ((nearDetFraction (n, i)).1 : ℚ) / (nearDetFraction (n, i)).2 = nearDetMass n i := by
  refine ⟨by simp [nearDetFraction]; positivity, ?_⟩
  have hle : n - 1 ≤ n * n := (Nat.sub_le n 1).trans (Nat.le_mul_self n)
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [nearDetFraction, nearDetMass]
  split_ifs with h
  · rw [Nat.cast_sub hle, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_one, pow_two]
    field_simp
  · simp [Nat.cast_mul, pow_two]
  · simp

/-- Example 2 has normalized nonnegative masses supported on `{1, …, n}`. -/
theorem nearDet_normalized (n : ℕ) (hn : 1 ≤ n) :
    (∀ i, 0 ≤ nearDetMass n i) ∧
    (∀ i, nearDetMass n i = 0 ↔ ¬ (1 ≤ i ∧ i ≤ n)) ∧
    ∑ i ∈ Finset.Icc 1 n, nearDetMass n i = 1 := by
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < n := by positivity
  have hsq : (0 : ℚ) < (n : ℚ)^2 := by positivity
  have hend : 0 < 1 - ((n : ℚ) - 1) / (n : ℚ)^2 := by
    rw [sub_pos, div_lt_iff₀ hsq]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold nearDetMass
    split_ifs
    · exact hend.le
    · positivity
    · rfl
  · intro i
    unfold nearDetMass
    by_cases h : i = n
    · subst i
      simp [hn, ne_of_gt hend]
    · have hiff : (1 ≤ i ∧ i < n) ↔ (1 ≤ i ∧ i ≤ n) := by omega
      simp [h, hiff, ne_of_gt hnpos]
  · have hsplit := Finset.insert_right_Ico hn
    rw [← hsplit, Finset.sum_insert (by simp)]
    have hearlier : ∀ i ∈ Finset.Ico 1 n, nearDetMass n i = 1 / (n : ℚ)^2 := by
      intro i hi
      have hh := Finset.mem_Ico.mp hi
      simp [nearDetMass, ne_of_lt hh.2, hh.1, hh.2]
    rw [Finset.sum_congr rfl hearlier]
    simp [nearDetMass, Nat.card_Ico, Nat.cast_sub hn, nsmul_eq_mul]
    ring

/-- The constant exponent two satisfies Example 2's bound at every larger
eligible size, whenever the output has positive mass at a witness size. -/
theorem nearDet_witness_bound (w n i : ℕ) (hw : 1 ≤ w)
    (hwn : w ≤ n) (hwi : 0 < nearDetMass w i) :
    1 / (n : ℚ)^2 ≤ nearDetMass n i := by
  have hs : 1 ≤ i ∧ i ≤ w := by
    by_contra h
    have hz := ((nearDet_normalized w hw).2.1 i).2 h
    rw [hz] at hwi
    exact (lt_irrefl 0) hwi
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (hw.trans hwn)
  have hsq : (0 : ℚ) < (n : ℚ)^2 := by positivity
  by_cases hi : i = n
  · rw [nearDetMass, ite_eq_left hi]
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hsq]
    nlinarith
  · have hil : i < n := by omega
    simp [nearDetMass, hi, hs.1, hil]

end UnknownSimulation
