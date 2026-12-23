module

public import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-! # Section 4.1: law of the inverted partial view

Companion proof for *Sampling from an Unknown Uniform Generator*.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace UnknownSimulation

/-- The uniform choices for an existing peer’s view after adding `u`.
The peer `v` itself is excluded. -/
def viewChoices {α : Type} [DecidableEq α] (V : Finset α) (u : α)
    (k : ℕ) (v : V) : Finset (Finset α) :=
  (insert u (V.erase v.val)).powersetCard k

/-- An existing peer's candidate set has size `V.card`. -/
theorem view_candidates_card {α : Type} [DecidableEq α] (V : Finset α)
    (u : α) (hu : u ∉ V) (v : V) :
    (insert u (V.erase v.val)).card = V.card := by
  rw [Finset.card_insert_of_notMem (fun h => hu (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem v.property]
  have hpos := Finset.card_pos.mpr ⟨v.val, v.property⟩
  omega

/-- In a uniform size-`k` view, the new peer is included with probability
`k / V.card`. -/
theorem view_inclusion_probability {α : Type} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (V : Finset α) (u : α) (hu : u ∉ V) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ V.card) (v : V) :
    uniformOn (viewChoices V u k v : Set (Finset α)) {W | u ∈ W} =
      (k : ℝ≥0∞) / V.card := by
  let candidates := insert u (V.erase v.val)
  let views := candidates.powersetCard k
  let good := views.filter fun W => u ∈ W
  have hc : candidates.card = V.card := view_candidates_card V u hu v
  have hgood : good.card = (V.card - 1).choose (k - 1) := by
    have heq : good = views.filter (({u} : Finset α) ⊆ ·) := by
      ext W
      simp [good]
    rw [heq]
    change (candidates.powersetCard k |>.filter (({u} : Finset α) ⊆ ·)).card = _
    rw [Finset.card_filter_powersetCard_subset]
    · simp [hc]
    · simp [candidates]
    · simpa using hk
  have hv : views.card = V.card.choose k := by simp [views, hc]
  have hevent : (views : Set (Finset α)) ∩ {W | u ∈ W} = (good : Set (Finset α)) := by
    ext W
    simp [good]
  change uniformOn (views : Set (Finset α)) {W | u ∈ W} = _
  rw [uniformOn, cond_apply views.finite_toSet.measurableSet, hevent,
    Measure.count_apply_finset, Measure.count_apply_finset, div_eq_mul_inv, mul_comm,
    ← div_eq_mul_inv, hgood, hv]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr ⟨v.val, v.property⟩)
  have hchoose : (s + 1).choose (r + 1) ≠ 0 := by
    apply Nat.ne_of_gt (Nat.choose_pos _)
    omega
  have hmul := Nat.add_one_mul_choose_eq s r
  have hh : ((s + 1 : ℕ) : ℝ≥0∞) * (s.choose r : ℝ≥0∞) =
      ((s + 1).choose (r + 1) : ℝ≥0∞) * ((r + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hmul
  rw [hr, hs]
  simp only [Nat.succ_sub_one]
  change (s.choose r : ℝ≥0∞) / ((s + 1).choose (r + 1) : ℕ) =
    ((r + 1 : ℕ) : ℝ≥0∞) / ((s + 1 : ℕ) : ℝ≥0∞)
  rw [ENNReal.div_eq_div_iff]
  · simpa only [mul_comm] using hh
  all_goals simp [hchoose]

/-- The inverted view has the joint law of independent inclusion with
probability `k / V.card`, for independently sampled uniform local views. -/
theorem inverted_view_law {α : Type} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (V : Finset α) (u : α) (hu : u ∉ V) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ V.card) (recipients : Finset V) :
    (Measure.pi fun v : V => uniformOn (viewChoices V u k v : Set (Finset α)))
        {views | ∀ v : V, u ∈ views v ↔ v ∈ recipients} =
      ∏ v : V, if v ∈ recipients then (k : ℝ≥0∞) / V.card else 1 - (k : ℝ≥0∞) / V.card := by
  classical
  let hit : Set (Finset α) := {W | u ∈ W}
  let localEvent (v : V) : Set (Finset α) := if v ∈ recipients then hit else hitᶜ
  have hprob (v : V) : IsProbabilityMeasure (uniformOn (viewChoices V u k v : Set (Finset α))) := by
    apply isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    apply Finset.coe_nonempty.mpr
    apply Finset.card_pos.mp
    rw [viewChoices, Finset.card_powersetCard, view_candidates_card V u hu v]
    exact Nat.choose_pos hkn
  have hbox : {views : V → Finset α | ∀ v : V, u ∈ views v ↔ v ∈ recipients} =
      Set.univ.pi localEvent := by
    ext views
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    apply forall_congr'
    intro v
    by_cases hv : v ∈ recipients <;> simp [hv, localEvent, hit]
  rw [hbox, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro v _
  have hhit := view_inclusion_probability V u hu k hk hkn v
  by_cases hv : v ∈ recipients
  · simpa [localEvent, hit, hv] using hhit
  · rw [ite_eq_right hv]
    simp only [localEvent, ite_eq_right hv]
    rw [prob_compl_eq_one_sub (Set.to_countable hit |>.measurableSet), hhit]

end UnknownSimulation
