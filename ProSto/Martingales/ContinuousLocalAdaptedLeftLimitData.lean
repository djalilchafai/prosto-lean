import ProSto.Martingales.ContinuousLocalCompactLeftAlmostSureLimit
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess

/-! Actual original-filtration adapted limit data, from the genuine common
compact subsequence and the raw finite-sum EReal-liminf construction. No
adapted version, subsequence, compact compatibility or target limit is an
input contract at this primitive-input endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_adaptedLeft_limit_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧
      StronglyAdapted F (continuousLocal_dyadicLeftLiminf M u) ∧
      (∀ ω, continuousLocal_dyadicLeftLiminf M u 0 ω=0) ∧
      ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0),
        continuousLocal_dyadicLeftLiminf M u t ω=
          (continuousLocal_compactLeftLimit hM K hK hbM hc T : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t ∧
        Tendsto (fun k => continuousLocal_globalDyadicLeft M (u k) t ω) atTop
          (𝓝 ((continuousLocal_compactLeftLimit hM K hK hbM hc T :
            Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)) := by
  obtain ⟨u,hu,hae⟩ := continuousLocal_compactLeft_ae_common_subsequence hM K hK hbM hc
  have hLift : ∀ᵐ ω ∂P, ∀ T n : ℕ, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0),
      continuousLocal_compactLeftLift P M hc T n ω t=continuousLocal_physicalLeftProcess M T n t ω := by
    apply ae_all_iff.2
    intro T
    apply ae_all_iff.2
    intro n
    exact continuousLocal_compactLeftLift_ae P M hc T n
  refine ⟨u,hu,continuousLocal_dyadicLeftLiminf_stronglyAdapted F M hM.stronglyAdapted u,
    continuousLocal_dyadicLeftLiminf_zero M u,?_⟩
  filter_upwards [hae,hLift] with ω hω hL
  intro T t
  have heval := ((ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) →L[ℝ] ℝ).continuous.tendsto
    ((continuousLocal_compactLeftLimit hM K hK hbM hc T : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω)).comp (hω T)
  change Tendsto (fun k => continuousLocal_compactLeftLift P M hc T (u k) ω t) atTop _ at heval
  have hseq : (fun k => continuousLocal_globalDyadicLeft M (u k) t ω)=
      (fun k => continuousLocal_compactLeftLift P M hc T (u k) ω t) := by
    funext k
    exact (congrFun (continuousLocal_globalDyadicLeft_on_horizon M (u k) T t t.prop.2) ω).trans (hL T (u k) t).symm
  have hraw : Tendsto (fun k => continuousLocal_globalDyadicLeft M (u k) t ω) atTop
      (𝓝 ((continuousLocal_compactLeftLimit hM K hK hbM hc T : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)) := by
    rw [hseq]
    exact heval
  exact ⟨continuousLocal_real_liminf_toReal hraw,hraw⟩

end
end ProSto.Martingales
