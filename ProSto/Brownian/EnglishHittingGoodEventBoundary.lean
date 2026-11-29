import ProSto.Brownian.EnglishHittingTimeRawBoundary
import ProSto.Brownian.EnglishHittingSourceCompanions

/-! The good-path event can belong to every past even though the original
first hit of level one is not a stopping time for that filtration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_hitting_good_event_in_every_past_counterexample :
    ∃ (H : Set ℝ≥0) (C : Set EnglishHittingRaw.Sample),
      IsSourceFilteredBrownian 1 EnglishHittingRaw.P EnglishHittingRaw.F
        (RawNondegenerateBoundary.B H) ∧
      (∀ t, MeasurableSet[EnglishHittingRaw.F t] C) ∧ EnglishHittingRaw.P C = 1 ∧
      (∀ ω ∈ C, Continuous (fun t => EnglishHittingRaw.scalar H t ω) ∧
        EnglishHittingRaw.scalar H 0 ω = 0) ∧
      (∀ t : ℝ≥0, C ∩ {ω | brownianLevelHittingTime (EnglishHittingRaw.scalar H) 1 ω ≤ t} =
        C ∩ {ω | 1 ≤ sourceRationalPathSup (EnglishHittingRaw.scalar H) t ω}) ∧
      ¬IsStoppingTime EnglishHittingRaw.F (brownianLevelHittingTime (EnglishHittingRaw.scalar H) 1) := by
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  let D := range (Sum.inl : SourceWienerPath 1 → EnglishHittingRaw.Sample)
  let B := EnglishHittingRaw.scalar H
  let C := D ∩ {ω | B 0 ω = 0}
  have hb := RawNondegenerateBoundary.B_isBrownian H
  have hm (t : ℝ≥0) : MeasurableSet[EnglishHittingRaw.F t] D := by
    exact @measurableSet_range_inl (SourceWienerPath 1) ℝ≥0 inferInstance (sourceWienerFiltration 1 t)
  have hC (t : ℝ≥0) : MeasurableSet[EnglishHittingRaw.F t] C :=
    (hm t).inter ((measurableSet_singleton (0 : ℝ)).preimage
      (((measurable_pi_apply 0).comp (hb.adapted 0)).mono
        (EnglishHittingRaw.F.mono (show (0:ℝ≥0) ≤ t from zero_le)) le_rfl))
  have hD : EnglishHittingRaw.P D = 1 := by
    change (sourceWienerMeasure 1).map Sum.inl D = 1
    rw [Measure.map_apply measurable_inl (EnglishHittingRaw.F.le 0 _ (hm 0))]
    simp [D]
  have hprob : EnglishHittingRaw.P C = 1 := by
    rw [← measure_univ (μ := EnglishHittingRaw.P)] at hD ⊢
    apply (ae_mem_iff_measure_eq (EnglishHittingRaw.F.le 0 _ (hC 0)).nullMeasurableSet).mp
    filter_upwards [(ae_mem_iff_measure_eq (EnglishHittingRaw.F.le 0 _ (hm 0)).nullMeasurableSet).mpr hD,hb.zero_ae] with ω hd hz
    exact ⟨hd,congrFun hz 0⟩
  have hgood (ω) (hω : ω ∈ C) : Continuous (fun t => B t ω) ∧ B 0 ω = 0 := by
    refine ⟨?_,hω.2⟩
    obtain ⟨u,hu⟩ := hω.1
    subst ω
    exact (continuous_apply 0).comp u.continuous
  refine ⟨H,C,hb,hC,hprob,hgood,?_,EnglishHittingRaw.hit_not_stopping H hH⟩
  intro t
  ext ω
  constructor
  · exact fun ⟨h,h'⟩ => ⟨h,(source_hit_nonnegative_iff_rational_sup B 1 zero_le_one t ω
        (hgood ω h).1 (hgood ω h).2).mp h'⟩
  · exact fun ⟨h,h'⟩ => ⟨h,(source_hit_nonnegative_iff_rational_sup B 1 zero_le_one t ω
        (hgood ω h).1 (hgood ω h).2).mpr h'⟩

end ProSto.Brownian
