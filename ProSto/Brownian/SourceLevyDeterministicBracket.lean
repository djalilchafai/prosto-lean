import ProSto.Martingales.ContinuousLocalIntrinsicClockLocalizationStage
import ProSto.Martingales.ContinuousLocalAuxiliaryClockLevelCompensation
import ProSto.Martingales.ContinuousLocalCompletedMartingaleReflection
import ProSto.Martingales.ContinuousLocalDyadicClockPathRatio

/-! A deterministic intrinsic clock turns an original-space centered local
martingale and its centered compensated square into true martingales. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Martingales
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem martingale_of_matching_on_horizons
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted F U)
    (h : ∀ T : ℝ≥0, ∃ N : ℝ≥0 → Ω → ℝ, Martingale N F P ∧ ∀ t ≤ T, N t =ᵐ[P] U t) :
    Martingale U F P := by
  refine ⟨ha,?_⟩
  intro s t hst
  obtain ⟨N,hN,he⟩ := h t
  exact (condExp_congr_ae (he t le_rfl).symm).trans ((hN.2 s t hst).trans (he s hst))

theorem levy_deterministic_bracket_centered_martingales
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {c : ℝ}
    (hA : IsSourceContinuousBracket F P M (fun t _ => (t:ℝ)*c)) :
    let Y := fun t ω => M t ω-M 0 ω
    Martingale Y F P ∧ Martingale (fun t ω => (Y t ω)^2-(t:ℝ)*c) F P := by
  let Y := fun t ω => M t ω-M 0 ω
  let U := fun (t : ℝ≥0) ω => (Y t ω)^2-(t:ℝ)*c
  have ha : StronglyAdapted F Y := fun t => (hA.local_martingale.1 t).sub
    ((hA.local_martingale.1 0).mono (F.mono bot_le))
  have hu : StronglyAdapted F U := fun t => ((ha t).pow 2).sub stronglyMeasurable_const
  let G := continuousLocalCompletedAugmentedFiltration P F
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  have lift {V : ℝ≥0 → Ω → ℝ} (hV : StronglyAdapted F V) :
      StronglyAdapted G (fun t (ω : NullMeasurableSpace Ω P) => V t ω) := fun t =>
    (show StronglyMeasurable[(continuousLocalCompletionFiltration P F) t] (V t) from hV t).mono
      (brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) t)
  obtain ⟨X,C,hXC,hxc,hx0,hcc,hc0,hmon,he,hN,_⟩ :=
    continuousLocal_intrinsic_clock_localization P F M _ hA
  have before (T : ℝ≥0) : ∃ n : ℕ, ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      (T : WithTop ℝ≥0) ≤ brownianLevelHittingTime C ((n:ℝ)+1) ω := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((T:ℝ)*c)
    refine ⟨n,he.mono fun ω hω => continuousLocal_before_clockLevel C ω (hcc ω) (hmon ω) _ T ?_⟩
    rw [← (hω T).2]
    linarith
  constructor
  · apply continuousLocal_martingale_of_completed_augmentation P F Y ha
    apply martingale_of_matching_on_horizons (lift ha)
    intro T
    obtain ⟨n,hn⟩ := before T
    refine ⟨_,hN n,fun t ht => ?_⟩
    filter_upwards [hn,he] with ω hb heq
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hb)]
    exact (heq t).1.symm
  · apply continuousLocal_martingale_of_completed_augmentation P F U hu
    apply martingale_of_matching_on_horizons (lift hu)
    intro T
    obtain ⟨n,hn⟩ := before T
    refine ⟨_,continuousLocal_auxiliaryClockLevel_compensation
      (continuousLocalCompletedAugmentedFiltration_complete P F) hXC hxc hx0 hcc hc0 n,fun t ht => ?_⟩
    filter_upwards [hn,he] with ω hb heq
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hb)]
    change (X t ω)^2-C t ω = (M t ω-M 0 ω)^2-(t:ℝ)*c
    rw [← (heq t).1,← (heq t).2]

end ProSto.Brownian
