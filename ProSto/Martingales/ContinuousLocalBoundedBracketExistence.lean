import ProSto.Martingales.ContinuousLocalBoundedQuadraticCandidate
import ProSto.Martingales.ContinuousLocalQuadraticLimitMonotone
import ProSto.Martingales.ContinuousLocalPastBoundedMultiplier
import ProSto.Martingales.ContinuousLocalSourceDeterministicStop

/-! Genuine intrinsic bracket construction for bounded continuous true
martingales on the original filtration. The generic continuous-local
localization assembly and all-mesh source-QV identification remain open. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_bounded_intrinsicBracket_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A := by
  obtain ⟨u,hu,hR,hRc,hR0,hR2,hL2,hdata⟩ :=
    continuousLocal_adaptedLeft_martingale_limit hM K hK hbM hc
  let A := continuousLocal_boundedQuadraticCandidate M u
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hc,hRc] with ω hω hrω
    exact ((hω.pow 2).sub continuous_const).sub (continuous_const.mul hrω)
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) := by
    filter_upwards [hc,hdata] with ω hω hdω
    apply continuousLocal_physicalQuadratic_limit_monotone (fun t => M t ω) (fun t => A t ω)
      hω u (continuousLocal_indices_ge_tendsto hu)
    intro T t ht
    have hh := continuousLocal_physicalQuadratic_candidate_limit M u T t ht ω (hdω T ⟨t,⟨bot_le,ht⟩⟩)
    exact hh
  have h0 := martingale_const_fun F P (hM.stronglyMeasurable 0) (hM.integrable 0)
  have hcenter : Martingale (fun t ω => M t ω-M 0 ω) F P := hM.sub h0
  have hmul : Martingale (fun t ω => M 0 ω*(M t ω-M 0 ω)) F P := by
    apply continuousLocal_past_bounded_multiplier hcenter 0
    · intro t ht
      have he : t=0 := le_antisymm ht bot_le
      simp [he]
    · exact hM.stronglyMeasurable 0
    · exact hbM.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω 0)
  have hcomp : Martingale (fun t ω => (M t ω-M 0 ω)^2-A t ω) F P := by
    convert (hR.smul (2 : ℝ)).sub (hmul.smul (2 : ℝ)) using 1
    funext t ω
    dsimp [A,continuousLocal_boundedQuadraticCandidate]
    ring
  have hcompc : ∀ᵐ ω ∂P, Continuous (fun t => (M t ω-M 0 ω)^2-A t ω) := by
    filter_upwards [hc,hAc] with ω hmω haω
    exact ((hmω.sub continuous_const).pow 2).sub haω
  exact ⟨A,{
    local_martingale := continuousSourceMartingale_isLocal hM hc
    adapted := continuousLocal_boundedQuadraticCandidate_stronglyAdapted F M hM.stronglyAdapted u
    continuous_ae := hAc
    zero_ae := Eventually.of_forall (continuousLocal_boundedQuadraticCandidate_zero M u)
    monotone_ae := hmono
    compensated_local := continuousSourceMartingale_isLocal hcomp hcompc }⟩

end
end ProSto.Martingales
