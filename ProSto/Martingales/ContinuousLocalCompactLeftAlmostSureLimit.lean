import ProSto.Martingales.ContinuousLocalCompactLeftRestriction
import ProSto.Martingales.ContinuousLocalCountableLpAlmostSureSubsequence

/-! A single actual dyadic sequence gives almost-sure compact-path limits
on all integer horizons, from primitive bounded true-martingale and AE
continuity data. No common subsequence or uniform-path limit is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_compactLeft_ae_common_subsequence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧ ∀ᵐ ω ∂P, ∀ T : ℕ,
      Tendsto (fun k => continuousLocal_compactLeftLift P M hc T (u k) ω) atTop
        (𝓝 ((continuousLocal_compactLeftLimit hM K hK hbM hc T :
          Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω)) := by
  obtain ⟨u,hu,hae⟩ := continuousLocal_countableLp_ae_common_subsequence P
    (fun T : ℕ => C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ))
    (fun T => continuousLocal_compactLeftLp hM K hK hbM hc T)
    (fun T => continuousLocal_compactLeftLimit hM K hK hbM hc T)
    (fun T => continuousLocal_compactLeftLimit_tendsto hM K hK hbM hc T)
  have hrep : ∀ᵐ ω ∂P, ∀ T n : ℕ,
      (continuousLocal_compactLeftLp hM K hK hbM hc T n : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω=
        continuousLocal_compactLeftLift P M hc T n ω := by
    apply ae_all_iff.2
    intro T
    apply ae_all_iff.2
    intro n
    exact (continuousLocal_compactLeft_memLp hM K hK hbM hc T n).coeFn_toLp
  refine ⟨u,hu,?_⟩
  filter_upwards [hae,hrep] with ω hω hr
  intro T
  exact (hω T).congr' (Eventually.of_forall (fun k => hr T (u k)))

end
end ProSto.Martingales
