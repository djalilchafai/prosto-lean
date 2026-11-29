import ProSto.Brownian.ItoSourceCompletedCrossHorizonIsometry
import ProSto.Brownian.ItoSourceNestedHorizonEnergy

/-! Every actual finite adapted interval family is compared directly with
the constructed source completion. No desired identification or convergence
contract is imposed; the actual dyadic density and difference isometry
supply the comparison. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceItoIntervalFamily_completed_edist
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {ι : Type*} [Fintype ι] (a : ItoSourceIntervalFamily P F ι)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    edist (a.integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE)=
      edist a.globalTimeLp (sourceItoHorizonLp H (fun t => (hH t).mono (F.le t) le_rfl) hc T hE) := by
  obtain ⟨b,L,hL,hb,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  have hbg := ItoSourceDyadicElement.globalTimeLp_tendsto b H
    (fun t => (hH t).mono (F.le t) le_rfl) hc hE L hL hb
  have hleft : Tendsto (fun n => edist (a.integralLp hB j) ((b n).integralLp hB j)) atTop
      (𝓝 (edist (a.integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE))) := tendsto_const_nhds.edist hI
  have hright : Tendsto (fun n => edist a.globalTimeLp (b n).globalTimeLp) atTop
      (𝓝 (edist a.globalTimeLp (sourceItoHorizonLp H (fun t => (hH t).mono (F.le t) le_rfl) hc T hE))) :=
    tendsto_const_nhds.edist hbg
  have he (n : ℕ) : edist (a.integralLp hB j) ((b n).integralLp hB j)=
      edist a.globalTimeLp (b n).globalTimeLp := by
    rw [← (b n).intervalFamily_integralLp hB j,a.integralLp_edist hB j,
      (b n).intervalFamily_globalTimeLp]
  have hl : Tendsto (fun n => edist a.globalTimeLp (b n).globalTimeLp) atTop
      (𝓝 (edist (a.integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE))) := by
    simpa only [he] using hleft
  exact tendsto_nhds_unique hl hright

end
end ProSto.Brownian
