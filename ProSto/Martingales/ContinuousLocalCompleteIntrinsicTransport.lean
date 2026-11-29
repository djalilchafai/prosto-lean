import ProSto.Martingales.ContinuousLocalCompleteVersionTransport
import ProSto.Martingales.ContinuousLocalIntrinsicVersionTransport

/-! Intrinsic brackets transport between actually adapted AE-continuous
versions on a null-complete filtration. The null-completeness assumption is
explicit and is not asserted for an arbitrary original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_intrinsic_of_indistinguishable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {M N A C : ℝ≥0 → Ω → ℝ} (hF : BrownianCompleteFiltration P F)
    (hA : IsSourceContinuousBracket F P M A)
    (hn : StronglyAdapted F N) (hc : StronglyAdapted F C)
    (hnc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hcc : ∀ᵐ ω ∂P, Continuous (fun t => C t ω))
    (heM : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω)
    (heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) :
    IsSourceContinuousBracket F P N C := by
  refine ⟨continuousLocal_complete_isLocal_of_indistinguishable hF hA.local_martingale hn hnc heM,
    hc,hcc,?_,?_,?_⟩
  · filter_upwards [hA.zero_ae,heA] with ω hω he
    rw [← he 0]
    exact hω
  · filter_upwards [hA.monotone_ae,heA] with ω hω he
    intro s t hst
    change C s ω ≤ C t ω
    rw [← he s,← he t]
    exact hω hst
  · apply continuousLocal_complete_isLocal_of_indistinguishable hF hA.compensated_local
    · intro t
      exact ((hn t).sub ((hn 0).mono (F.mono bot_le))).pow 2 |>.sub (hc t)
    · filter_upwards [hnc,hcc] with ω hm ha
      exact ((hm.sub continuous_const).pow 2).sub ha
    · filter_upwards [heM,heA] with ω hm ha
      intro t
      rw [hm t,hm 0,ha t]

end
end ProSto.Martingales
