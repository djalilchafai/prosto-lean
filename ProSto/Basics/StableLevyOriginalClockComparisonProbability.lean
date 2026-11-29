import ProSto.Basics.StableLevyOriginalClockBadEventInclusion

/-! The actual augmented-space clock-comparison probability is bounded
by the three actual marginal bad-event probabilities. Projection laws
come from the independently adjoined clock product, without completing
the original measurable space or changing its iid process. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyOriginal_clock_comparison_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ) (C r : ℝ) (hC : |-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ)| ≤ C)
    (hbound : (1+C)*(3 : ℝ)^M*(M : ℝ)*(δ/(T : ℝ)) ≤ r) :
    stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n)
      {ω | r < dist (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω)
        (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω.2)} ≤
      sourcePoissonGoodClockLaw (stableLevyOriginalPoissonizationRate n)
        {w | δ < stableLevyOriginalPoissonClockMaximum n (T+1) w}+
      P (stableLevyOriginalFiniteWindowBadEvent X a ε n (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ)))+
      P {ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω} := by
  haveI := sourcePoissonGoodClockLaw_probability _ (stableLevyOriginalPoissonizationRate_positive n)
  let Q := stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n)
  have hfst : MeasurePreserving (Prod.fst : SourcePoissonGoodClock × Ω → SourcePoissonGoodClock)
      Q (sourcePoissonGoodClockLaw (stableLevyOriginalPoissonizationRate n)) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : SourcePoissonGoodClock × Ω → Ω) Q P := measurePreserving_snd
  have hclockMeas : MeasurableSet {w | δ < stableLevyOriginalPoissonClockMaximum n (T+1) w} :=
    measurableSet_lt measurable_const (stableLevyPoissonClockMaximum_measurable _ _)
  have hwindowMeas := stableLevyOriginalFiniteWindowBadEvent_measurable X hm a ε n
    (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ))
  have hcountMeas : MeasurableSet {ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω} :=
    measurableSet_lt measurable_const (stableLevyOriginalRareCount_measurable X hm a ε n _)
  have hF (s : Set SourcePoissonGoodClock) (hs : MeasurableSet s) : Q (Prod.fst ⁻¹' s) =
      sourcePoissonGoodClockLaw (stableLevyOriginalPoissonizationRate n) s := by
    rw [← Measure.map_apply hfst.measurable hs,hfst.map_eq]
  have hS (s : Set Ω) (hs : MeasurableSet s) : Q (Prod.snd ⁻¹' s) = P s := by
    rw [← Measure.map_apply hsnd.measurable hs,hsnd.map_eq]
  apply (measure_mono (stableLevyOriginal_clock_bad_event_inclusion X μ a ε n hn T hT δ hδ hδ1 M C r hC hbound)).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (measure_union_le _ _) le_rfl).trans_eq
  rw [show {ω : SourcePoissonGoodClock × Ω | δ < stableLevyOriginalPoissonClockMaximum n (T+1) ω.1} =
      Prod.fst ⁻¹' {w | δ < stableLevyOriginalPoissonClockMaximum n (T+1) w} from rfl,
    hF _ hclockMeas]
  rw [show {ω : SourcePoissonGoodClock × Ω | ω.2 ∈ stableLevyOriginalFiniteWindowBadEvent X a ε n
      (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ))} =
      Prod.snd ⁻¹' stableLevyOriginalFiniteWindowBadEvent X a ε n
        (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ)) from rfl,hS _ hwindowMeas]
  rw [show {ω : SourcePoissonGoodClock × Ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω.2} =
      Prod.snd ⁻¹' {ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω} from rfl,hS _ hcountMeas]

end ProSto.Basics
