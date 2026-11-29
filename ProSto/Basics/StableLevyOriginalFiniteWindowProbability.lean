import ProSto.Basics.StableLevyOriginalRareIndicators

/-! Actual finite-window large-mark probabilities follow directly from
the original common marginal law and a finite union bound. Independence
is unnecessary for this estimate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalFiniteWindowBadEvent {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (I : Finset ℕ) : Set Ω :=
  {ω | ∃ j ∈ I,X j ω ∈ stableLevyLargeJumpEvent (a n) ε}

theorem stableLevyOriginalFiniteWindowBadEvent_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (I : Finset ℕ) :
    MeasurableSet (stableLevyOriginalFiniteWindowBadEvent X a ε n I) := by
  have he : stableLevyOriginalFiniteWindowBadEvent X a ε n I =
      ⋃ j ∈ I,(X j) ⁻¹' stableLevyLargeJumpEvent (a n) ε := by ext ω;simp [stableLevyOriginalFiniteWindowBadEvent]
  rw [he]
  exact MeasurableSet.biUnion I.finite_toSet.countable (fun j _ => (stableLevyLargeJumpEvent_measurable _ _).preimage (hm j))

theorem stableLevyOriginalFiniteWindow_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (I : Finset ℕ) :
    P (stableLevyOriginalFiniteWindowBadEvent X a ε n I) ≤
      ENNReal.ofReal ((I.card : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ)) := by
  have he : stableLevyOriginalFiniteWindowBadEvent X a ε n I =
      ⋃ j ∈ I,(X j) ⁻¹' stableLevyLargeJumpEvent (a n) ε := by ext ω;simp [stableLevyOriginalFiniteWindowBadEvent]
  rw [he]
  apply (measure_biUnion_finset_le I _).trans_eq
  have hpre (j : ℕ) : P ((X j) ⁻¹' stableLevyLargeJumpEvent (a n) ε) = μ (stableLevyLargeJumpEvent (a n) ε) := by
    rw [← Measure.map_apply (hm j) (stableLevyLargeJumpEvent_measurable _ _),(hl j).map_eq]
  simp_rw [hpre]
  rw [Finset.sum_const, nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  congr 1
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

end ProSto.Basics
