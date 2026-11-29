import ProSto.Basics.StableLevyJ1CylindricalLawUniqueness
import ProSto.Basics.StableLevySeriesFiniteObservationLaws
import ProSto.Basics.StableLevySeriesTruncationWeakLimit

/-! The constructed independent-band process has the same actual Borel
J1 trajectory law as the previously constructed canonical stable process.
This is derived from the actual finite laws and measurable trajectory
maps; no path-law reconstruction or equality contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesJ1Law_eq_canonical (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    stableLevySeriesJ1Law α p hα2 T =
      (stableLevyCanonicalLaw α p hα hα2 hp0 hp1).map (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  apply stableLevyJ1_coordinate_model_law_unique
    (stableLevySeriesProcessInput α p) (stableLevyCanonicalLaw α p hα hα2 hp0 hp1)
    (stableLevySeriesJ1Trajectory α p hα2 T) (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T)
    (fun t => stableLevySeriesProcess_measurable α p hα2 _) (fun t => stableLevyCanonicalProcess_measurable α p hα hα2 hp0 hp1 _)
  intro I
  have hs := stableLevySeriesProcess_finite_observation_law α p hα hα2 hp0 hp1 (stableLevyJ1ScaledTime T) I
  have hc := stableLevyCanonicalProcess_finite_observation_law α p hα hα2 hp0 hp1 (stableLevyJ1ScaledTime T) I
  exact hs.map_eq.trans hc.map_eq.symm

theorem stableLevySeriesTruncation_J1_canonical_distribution (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    letI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
    TendstoInDistribution (fun N => stableLevySeriesTruncationJ1Trajectory α p N T) atTop
      (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T) (fun _ => stableLevySeriesProcessInput α p)
      (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  haveI := stableLevySeriesJ1Law_probability α p hα hα2 hp0 hp1 T
  have hs := stableLevySeriesTruncation_J1_distribution α p hα hα2 hp0 hp1 T
  refine ⟨hs.forall_aemeasurable,(stableLevyCanonicalJ1Trajectory_measurable α p hα hα2 hp0 hp1 T).aemeasurable,?_⟩
  have he : (⟨stableLevySeriesJ1Law α p hα2 T,inferInstance⟩ : ProbabilityMeasure StableLevyJ1Path) =
      ⟨(stableLevyCanonicalLaw α p hα hα2 hp0 hp1).map (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T),inferInstance⟩ :=
    Subtype.ext (stableLevySeriesJ1Law_eq_canonical α p hα hα2 hp0 hp1 T)
  rw [← he]
  exact hs.tendsto

end ProSto.Basics
