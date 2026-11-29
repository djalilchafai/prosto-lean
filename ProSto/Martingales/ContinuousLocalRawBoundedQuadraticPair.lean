import ProSto.Martingales.ContinuousLocalBoundedActualQuadraticVariation
import ProSto.Martingales.ContinuousLocalRawBracketVersion
import ProSto.Martingales.ContinuousLocalQuadraticVersionTransport

/-! On an explicitly complete auxiliary filtration, a raw-continuous
bounded martingale has a raw-continuous increasing clock with both genuine
intrinsic and actual source-QV properties. Completeness is an explicit
auxiliary-stage input, not an added original-space source assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_raw_bounded_quadratic_pair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hF : BrownianCompleteFiltration P F) (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous (fun t => M t ω)) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M C ∧
      IsSourceContinuousQuadraticVariation F P M C ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ ω, C 0 ω=0) ∧
      (∀ ω, Monotone (fun t => C t ω)) ∧
      Martingale (fun t ω => (M t ω-M 0 ω)^2-C t ω) F P := by
  obtain ⟨A,ha,hq,hcomp⟩ := continuousLocal_bounded_intrinsic_and_actualQV_exists hM K hK hbM
    (Eventually.of_forall hc)
  obtain ⟨N,C,hnc,hnraw,hcraw,hc0,hmono,he⟩ := continuousLocal_raw_intrinsic_pair_aux hF ha
  have heM : ∀ᵐ ω ∂P, ∀ t, N t ω=M t ω := he.mono (fun ω hω t => (hω t).1.symm)
  have heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω := he.mono (fun ω hω t => (hω t).2)
  have hmc : IsSourceContinuousBracket F P M C :=
    continuousLocal_intrinsicBracket_of_indistinguishable hnc hM.stronglyAdapted hnc.adapted hc hcraw
      heM (Eventually.of_forall (fun ω t => rfl))
  have hqc : IsSourceContinuousQuadraticVariation F P M C :=
    continuousLocal_actualQV_of_indistinguishable hq hmc.adapted
      (Eventually.of_forall (fun ω t => rfl)) heA
  have hcompc : Martingale (fun t ω => (M t ω-M 0 ω)^2-C t ω) F P := by
    apply hcomp.congr
    · intro t
      exact ((hM.stronglyMeasurable t).sub ((hM.stronglyMeasurable 0).mono (F.mono bot_le))).pow 2 |>.sub
        (hmc.adapted t)
    · intro t
      filter_upwards [heA] with ω hω
      rw [hω t]
  exact ⟨C,hmc,hqc,hcraw,hc0,hmono,hcompc⟩

end
end ProSto.Martingales
