import ProSto.Martingales.ContinuousLocalCompleteIntrinsicTransport
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV

/-! Full intrinsic/source-QV equivalence and bracket existence on the explicit
null-complete filtration domain. AE continuity suffices; raw continuity and
moments are derived internally. This does not add null completeness to the
original-space SLLN interface or assert the converse on incomplete filtrations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_actualQV_intrinsic {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (hF : BrownianCompleteFiltration P F)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    IsSourceContinuousBracket F P M A := by
  obtain ⟨N,hn,hnc,hnl,heM⟩ := continuousLocal_raw_continuous_version_aux hF hM
  obtain ⟨C,hc,hcc,hc0,hcm,heA⟩ := continuousLocal_complete_raw_clock_version hF A
    hA.adapted hA.continuous_ae hA.zero_ae hA.monotone_ae
  have hNQ := continuousLocal_actualQV_of_indistinguishable hA hc heM heA
  obtain ⟨D,hDI,hDQ,hdc,hd0,hdm⟩ := continuousLocal_complete_raw_quadratic_clock_exists hF N hnl hnc
  have heCD := hNQ.indistinguishable hDQ
  have hCI := continuousLocal_intrinsicBracket_of_indistinguishable hDI hn hc hnc hcc
    (Eventually.of_forall (fun ω t => rfl)) (heCD.mono (fun ω hω t => (hω t).symm))
  exact continuousLocal_complete_intrinsic_of_indistinguishable hF hCI hM.1 hA.adapted
    hM.2.1 hA.continuous_ae (heM.mono (fun ω hω t => (hω t).symm))
    (heA.mono (fun ω hω t => (hω t).symm))

 theorem continuousLocal_complete_intrinsic_iff_actualQV {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (hF : BrownianCompleteFiltration P F)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    IsSourceContinuousBracket F P M A ↔ IsSourceContinuousQuadraticVariation F P M A :=
  ⟨continuousLocal_intrinsicBracket_actualQV P F M A,
    continuousLocal_complete_actualQV_intrinsic hF M A hM⟩

 theorem continuousLocal_complete_intrinsic_exists {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (hF : BrownianCompleteFiltration P F)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A := by
  obtain ⟨N,hn,hnc,hnl,heM⟩ := continuousLocal_raw_continuous_version_aux hF hM
  obtain ⟨A,hi,hq,hac,ha0,ham⟩ := continuousLocal_complete_raw_quadratic_clock_exists hF N hnl hnc
  have hI := continuousLocal_complete_intrinsic_of_indistinguishable hF hi hM.1 hi.adapted
    hM.2.1 hi.continuous_ae (heM.mono (fun ω hω t => (hω t).symm))
    (Eventually.of_forall (fun ω t => rfl))
  exact ⟨A,hI,continuousLocal_intrinsicBracket_actualQV P F M A hI⟩

end
end ProSto.Martingales
