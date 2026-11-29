import ProSto.Brownian.ItoSourceCompletedElementaryAgreement
import ProSto.Brownian.WienerIntegralContinuousDoob

/-! Actual measurable compact continuous-path representatives from original
measurable time sections and AE continuous paths. A single measurable good
event supplies simultaneous agreement in time; it does not make raw paths
or arbitrary null modifications indistinguishable everywhere. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_compact_continuous_representative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∃ X : Ω → C(Icc (0 : ℝ≥0) T,ℝ), Measurable X ∧
      (∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) T, X ω t=M t ω) := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hgood (ω : Ω) (hω : ω ∉ N) : Continuous (fun t => M t ω) := by
    by_contra hn
    exact hω (hsub hn)
  let X (ω : Ω) : C(Icc (0 : ℝ≥0) T,ℝ) :=
    if hω : ω ∈ N then 0 else
      ⟨fun t => M t ω,(hgood ω hω).comp continuous_subtype_val⟩
  have he (t : Icc (0 : ℝ≥0) T) : (fun ω => X ω t)=(fun ω => if ω∈N then 0 else M t ω) := by
    funext ω
    by_cases hω : ω∈N <;> simp [X,hω]
  refine ⟨X,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_⟩
  · rw [he]
    exact measurable_const.ite hN (hm t)
  · have hn : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hn] with ω hω
    intro t
    simp [X,hω]

end
end ProSto.Brownian
