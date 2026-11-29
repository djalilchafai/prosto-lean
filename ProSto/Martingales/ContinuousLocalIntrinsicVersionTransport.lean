import ProSto.Martingales.ContinuousLocalVersionTransport

/-! Intrinsic compensated-square brackets transport under simultaneous path
AE equality only when actual new adaptation and continuity are provided. This
never asserts equality of raw filtrations or raw null-modified stopping values. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_intrinsicBracket_of_indistinguishable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {M N A C : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousBracket F P M A)
    (hn : StronglyAdapted F N) (hc : StronglyAdapted F C)
    (hnc : ∀ ω, Continuous (fun t => N t ω))
    (hcc : ∀ ω, Continuous (fun t => C t ω))
    (heM : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω)
    (heA : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) :
    IsSourceContinuousBracket F P N C := by
  refine ⟨continuousLocal_isLocal_of_indistinguishable hA.local_martingale hn hnc heM,
    hc,Eventually.of_forall hcc,?_,?_,?_⟩
  · filter_upwards [hA.zero_ae,heA] with ω hω he
    rw [← he 0]
    exact hω
  · filter_upwards [hA.monotone_ae,heA] with ω hω he
    intro s t hst
    change C s ω ≤ C t ω
    rw [← he s,← he t]
    exact hω hst
  · apply continuousLocal_isLocal_of_indistinguishable hA.compensated_local
    · intro t
      exact ((hn t).sub ((hn 0).mono (F.mono bot_le))).pow 2 |>.sub (hc t)
    · intro ω
      exact ((hnc ω).sub continuous_const).pow 2 |>.sub (hcc ω)
    · filter_upwards [heM,heA] with ω hm ha
      intro t
      rw [hm t,hm 0,ha t]

end
end ProSto.Martingales
