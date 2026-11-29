import ProSto.Brownian.BrownianRawNondegenerateBoundary
import ProSto.Brownian.EnglishHittingContinuousMeasurability
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Isolated D12 source boundary: the literal first hit need not be raw
measurable on an incomplete original Brownian probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
namespace EnglishHittingRaw
abbrev Sample := RawNondegenerateBoundary.Sample
abbrev P := RawNondegenerateBoundary.P
abbrev F := RawNondegenerateBoundary.F

def scalar (H : Set ℝ≥0) (t : ℝ≥0) (ω : Sample) : ℝ :=
  RawNondegenerateBoundary.B H t ω 0

theorem null_component_hit (H : Set ℝ≥0) (x : ℝ≥0) :
    brownianLevelHittingTime (scalar H) 1 (Sum.inr x) ≠ ∞ ↔ x∈H := by
  rw [brownianLevelHittingTime_ne_top_iff]
  by_cases hx : x∈H
  · simp only [hx,iff_true]
    exact ⟨x,by simp [scalar,RawNondegenerateBoundary.B,brownianNullComponentProcess,
      RawNondegenerateBoundary.spike,RawStoppingBoundary.process,hx]⟩
  · simp [scalar,RawNondegenerateBoundary.B,brownianNullComponentProcess,
      RawNondegenerateBoundary.spike,RawStoppingBoundary.process,hx]

theorem hit_not_measurable (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬Measurable (brownianLevelHittingTime (scalar H) 1) := by
  intro hm
  have hi := hm.comp (measurable_inr : Measurable (Sum.inr : ℝ≥0 → Sample))
  have he : (fun x : ℝ≥0 => brownianLevelHittingTime (scalar H) 1 (Sum.inr x)) ⁻¹'
      ({∞} : Set ℝ≥0∞)ᶜ = H := by
    ext x
    exact null_component_hit H x
  exact hH (he ▸ (measurableSet_singleton (∞ : ℝ≥0∞)).compl.preimage hi)

theorem hit_not_stopping (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬ IsStoppingTime F (brownianLevelHittingTime (scalar H) 1) := by
  intro ht
  exact hit_not_measurable H hH ht.measurable'

theorem original_filtration_not_complete (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬ BrownianCompleteFiltration P F := by
  intro hcomplete
  apply hit_not_measurable H hH
  exact brownianLevelHittingTime_measurable P F hcomplete (scalar H)
    (fun t => (measurable_pi_apply 0).comp ((RawNondegenerateBoundary.B_isBrownian H).adapted t))
    ((RawNondegenerateBoundary.B_isBrownian H).continuous_ae.mono
      (fun ω hω => (continuous_apply 0).comp hω)) 1

theorem original_measure_not_complete (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬ P.IsComplete := by
  intro hc
  let _ := hc
  have hz : P (Set.range (Sum.inr : ℝ≥0 → Sample))=0 := by
    change (sourceWienerMeasure 1).map Sum.inl (Set.range Sum.inr)=0
    rw [Measure.map_apply measurable_inl measurableSet_range_inr]
    simp
  have hn : P (Sum.inr '' H)=0 :=
    measure_mono_null (Set.image_subset_range _ _) hz
  have hm : MeasurableSet (Sum.inr '' H : Set Sample) := measurableSet_of_null hn
  exact hH (measurableSet_inr_image.mp hm)

theorem actual_source_counterexample : ∃ H : Set ℝ≥0,
    IsSourceFilteredBrownian 1 P F (RawNondegenerateBoundary.B H) ∧
    IsFrenchSourceBrownian 1 P (RawNondegenerateBoundary.B H) ∧
    (∀ᵐ ω ∂P, RawNondegenerateBoundary.B H 0 ω=0) ∧
    ¬ Measurable (brownianLevelHittingTime (scalar H) 1) ∧
    ¬ IsStoppingTime F (brownianLevelHittingTime (scalar H) 1) ∧
    ¬ BrownianCompleteFiltration P F ∧
    ¬ P.IsComplete ∧
    AEMeasurable (brownianLevelHittingTime (scalar H) 1) P := by
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  have hb := RawNondegenerateBoundary.B_isBrownian H
  exact ⟨H,hb,hb.isFrenchSourceBrownian,hb.zero_ae,
    hit_not_measurable H hH,hit_not_stopping H hH,original_filtration_not_complete H hH,
    original_measure_not_complete H hH,
    source_levelHit_aemeasurable P (scalar H)
      (fun t => (measurable_pi_apply 0).comp ((hb.adapted t).mono (F.le t) le_rfl))
      (hb.continuous_ae.mono (fun ω hω => (continuous_apply 0).comp hω)) 1⟩
end EnglishHittingRaw
end ProSto.Brownian
