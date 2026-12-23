module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Lemma 13: weighted binomial masses at neighboring sizes

Companion proof for §5.1.2 of *Sampling from an Unknown Uniform Generator*.
The public statement `bin_k_mass_mono` compares the following weighted masses
for `k ≥ 1`, `n ≥ k + 2`, and `j ≤ n`:

`(n - k + 1) * b(k, n, j) ≥ (n - k) * b(k, n - 1, j)`.

The proof reindexes the manuscript's
ratio by the number of failures in the smaller binomial law, then bounds its
minimum using the same two logarithmic estimates.
-/

@[expose] public section

namespace UnknownSimulation

/-- The probability of count `j` in the binomial distribution with `n` trials
and success probability `k/n`. The binomial coefficient gives mass zero when
`j > n`. -/
noncomputable def binKMass (k n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * ((k : ℝ) / n)^j * (1 - (k : ℝ) / n)^(n - j)

private theorem binKMass_as_fraction {k n j : ℕ} (hn : 0 < n) (hk : k ≤ n) (hj : j ≤ n) :
    binKMass k n j = (n.choose j : ℝ) * (k : ℝ)^j * ((n - k : ℕ) : ℝ)^(n - j) / (n : ℝ)^n := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hfail : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk]
    field_simp
  have hpow : (n : ℝ)^n = (n : ℝ)^j * (n : ℝ)^(n-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [binKMass, hfail, div_pow, div_pow, hpow]
  field_simp

/-- The reduced ratio, with `t` the number of failures in the smaller
binomial law, is proportional to this expression. -/
private noncomputable def failureFactor (h t : ℕ) : ℝ :=
  ((h : ℝ) / ((h : ℝ) - 1))^t / ((t : ℝ) + 1)

private theorem failureFactor_difference (h t : ℕ) (hh : 2 ≤ h) :
    failureFactor h (t + 1) - failureFactor h t =
      ((h : ℝ) / ((h : ℝ) - 1))^t * ((t : ℝ) + 2 - h) /
        (((h : ℝ) - 1) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh' : 0 < (h : ℝ) - 1 := by linarith
  unfold failureFactor
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem failureFactor_minimum (h t : ℕ) (hh : 2 ≤ h) :
    failureFactor h (h - 1) ≤ failureFactor h t := by
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh' : 0 < (h : ℝ) - 1 := by linarith
  have hbase : 0 ≤ (h : ℝ) / ((h : ℝ) - 1) := by positivity
  by_cases ht : h - 1 ≤ t
  · have hmon : MonotoneOn (failureFactor h) {i : ℕ | h - 1 ≤ i} := by
      apply monotoneOn_nat_Ici_of_le_succ
      intro i hi
      apply sub_nonneg.mp
      rw [failureFactor_difference h i hh]
      have hstep : h ≤ i + 2 := by omega
      have hstepR : (h : ℝ) ≤ (i : ℝ) + 2 := by exact_mod_cast hstep
      exact div_nonneg (mul_nonneg (pow_nonneg hbase _) (sub_nonneg.mpr hstepR)) (by positivity)
    exact hmon (by change h - 1 ≤ h - 1; exact le_rfl) (by exact ht) ht
  · have hanti : Antitone (fun i => failureFactor h (min i (h - 1))) := by
      apply antitone_nat_of_succ_le
      intro i
      by_cases hi : i < h - 1
      · rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ h - 1)]
        apply sub_nonpos.mp
        rw [failureFactor_difference h i hh]
        have hstep : i + 2 ≤ h := by omega
        have hstepR : (i : ℝ) + 2 ≤ h := by exact_mod_cast hstep
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hbase _) (sub_nonpos.mpr hstepR))
          (by positivity)
      · rw [min_eq_right (by omega : h - 1 ≤ i), min_eq_right (by omega : h - 1 ≤ i + 1)]
    have ht' : t ≤ h - 1 := by omega
    simpa [min_eq_left ht'] using hanti ht'

private theorem failureFactor_at_minimum (h : ℕ) (hh : 2 ≤ h) :
    Real.exp 1 ≤ ((h : ℝ) + 1) * failureFactor h (h - 1) := by
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0 : ℝ) < h := by positivity
  have hh' : 0 < (h : ℝ) - 1 := by linarith
  let H : ℝ := h
  have hH : 2 ≤ H := hhR
  change Real.exp 1 ≤ (H + 1) * ((H / (H - 1))^(h - 1) / (((h - 1 : ℕ) : ℝ) + 1))
  have hcast : ((h - 1 : ℕ) : ℝ) = H - 1 := by
    dsimp [H]
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  rw [hcast, sub_add_cancel]
  have hrewrite : (H + 1) * ((H / (H - 1))^(h - 1) / H) =
      (1 + 1/H) * (1 + 1/(H-1))^(h-1) := by
    have hratio : H / (H - 1) = 1 + 1 / (H - 1) := by
      have : H - 1 ≠ 0 := by dsimp [H]; exact hh'.ne'
      field_simp
      ring
    rw [hratio]
    field_simp
  rw [hrewrite]
  have hlog₁ := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / H by positivity)
  have hlog₂ := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / (H - 1) by positivity)
  have h₁ : 2 / (2 * H + 1) ≤ Real.log (1 + 1/H) := by
    convert hlog₁ using 1
    field_simp
    ring
  have h₂ : 2 / (2 * H - 1) ≤ Real.log (1 + 1/(H-1)) := by
    convert hlog₂ using 1
    have : H - 1 ≠ 0 := by dsimp [H]; exact hh'.ne'
    have : 2 * H - 1 ≠ 0 := by linarith
    have : 1 + 2 * (H - 1) ≠ 0 := by linarith
    field_simp
    ring
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, hcast]
  have hsum : 1 ≤ 2/(2*H+1) + (H-1) * (2/(2*H-1)) := by
    have hpos : 0 < 2*H-1 := by linarith
    calc
      1 ≤ 1 + (2*H-3) / ((2*H+1)*(2*H-1)) := by
        exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
      _ = _ := by field_simp; ring
  exact hsum.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by linarith)))

private theorem bin_k_mass_mono_succ (k r j : ℕ) (hk : 1 ≤ k) (hkr : k + 1 ≤ r) :
    ((r + 1 - k + 1 : ℕ) : ℝ) * binKMass k (r + 1) j ≥
      ((r + 1 - k : ℕ) : ℝ) * binKMass k r j := by
  have hr : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by positivity
  have hkr' : k ≤ r := by omega
  by_cases hj : j ≤ r
  · let h := r + 1 - k
    let t := r - j
    let H : ℝ := h
    let R : ℝ := r
    have hh : 2 ≤ h := by dsimp [h]; omega
    have hH : 2 ≤ H := by
      dsimp [H]
      exact_mod_cast hh
    have hH' : 0 < H - 1 := by linarith
    have hR : 0 < R := hrR
    have ht1 : 0 < (t : ℝ) + 1 := by positivity
    have hscale : ((R+1)/R)^r ≤ (H+1) * failureFactor h t := by
      calc
        _ = (1 + (r : ℝ)⁻¹)^r := by
          congr 1
          dsimp [R]
          field_simp
        _ ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
        _ ≤ (H+1) * failureFactor h (h-1) := failureFactor_at_minimum h hh
        _ ≤ _ := mul_le_mul_of_nonneg_left (failureFactor_minimum h t hh) (by positivity)
    have hscaled :
        (R+1)^r / R^r ≤ ((H+1)*H^t) / ((H-1)^t*((t : ℝ)+1)) := by
      rw [div_pow] at hscale
      refine hscale.trans_eq ?_
      unfold failureFactor
      change (H+1) * ((H/(H-1))^t / ((t : ℝ)+1)) = _
      rw [div_pow]
      field_simp
    have hfrac : (H-1)^t / R^r ≤
        (H+1)*H^t / (((t : ℝ)+1)*(R+1)^r) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hf := (div_le_div_iff₀ (by positivity) (by positivity)).1 hscaled
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hf
    have hchoose : ((r+1).choose j : ℝ) =
        (r.choose j : ℝ) * (R+1) / ((t : ℝ)+1) := by
      apply (eq_div_iff ht1.ne').2
      have hc := Nat.choose_mul_succ_eq r j
      rw [show r+1-j = t+1 by dsimp [t]; omega] at hc
      dsimp [R]
      exact_mod_cast hc.symm
    have hfail : ((r-k : ℕ) : ℝ) = H-1 := by
      dsimp [H, h]
      have eq : r+1-k = (r-k)+1 := by omega
      rw [eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [binKMass_as_fraction (by omega : 0 < r+1) (by omega : k ≤ r+1)
      (by omega : j ≤ r+1), binKMass_as_fraction hr hkr' hj, hfail, hchoose]
    have hjexp : r+1-j = t+1 := by dsimp [t]; omega
    rw [hjexp]
    change H * ((r.choose j : ℝ) * (k : ℝ)^j * (H-1)^t / R^r) ≤
      ((h+1 : ℕ) : ℝ) *
        ((r.choose j : ℝ) * (R+1) / ((t : ℝ)+1) * (k : ℝ)^j *
          H^(t+1) / ((r+1 : ℕ) : ℝ)^(r+1))
    push_cast
    calc
      _ = (H * (r.choose j : ℝ) * (k : ℝ)^j) * ((H-1)^t / R^r) := by ring
      _ ≤ (H * (r.choose j : ℝ) * (k : ℝ)^j) *
          ((H+1)*H^t / (((t : ℝ)+1)*(R+1)^r)) := by
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by
        change _ = (H+1) * ((r.choose j : ℝ) * (R+1) / ((t : ℝ)+1) *
          (k : ℝ)^j * H^(t+1) / (R+1)^(r+1))
        rw [pow_succ H, pow_succ (R+1)]
        field_simp
  · have hzero : binKMass k r j = 0 := by
      simp [binKMass, Nat.choose_eq_zero_of_lt (by omega : r < j)]
    rw [hzero, mul_zero, binKMass]
    have hle : (k : ℝ) ≤ ((r+1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ r+1 by omega)
    have hpos : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
    have hfail : 0 ≤ 1 - (k : ℝ) / ((r+1 : ℕ) : ℝ) := sub_nonneg.mpr ((div_le_one hpos).2 hle)
    positivity

/-- Lemma 13. For a known positive integer `k` and `n ≥ k + 2`, the
weighted mass at every count `j ≤ n` for `Bin(n, k/n)` dominates the
corresponding weighted mass for `Bin(n-1, k/(n-1))`. -/
theorem bin_k_mass_mono (k n j : ℕ)
    (hk : 1 ≤ k) (hn : k + 2 ≤ n) (_hj : j ≤ n) :
    ((n - k + 1 : ℕ) : ℝ) * binKMass k n j ≥
      ((n - k : ℕ) : ℝ) * binKMass k (n - 1) j := by
  have hs : (n - 1) + 1 = n := by omega
  simpa only [hs] using bin_k_mass_mono_succ k (n - 1) j hk (by omega)

end UnknownSimulation
