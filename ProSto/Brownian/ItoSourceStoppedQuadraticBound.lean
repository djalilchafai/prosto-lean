import ProSto.Brownian.ItoSourceContinuousLevelStopping
import ProSto.Brownian.ItoSourceCadlagJointMeasurability
import ProSto.Brownian.ContinuousBoundedStoppingDyadic

/-! A stopped second-moment bound from an actual quadratic-compensator
martingale. Bounded optional stopping, measurability and integrability of
the sampled energy are derived explicitly on the given filtered space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_stopped_quadratic_integral_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ ω, Continuous (fun t => M t ω)) (hAC : ∀ ω, Continuous (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ) (R : ℝ≥0) (hb : ∀ ω, τ ω ≤ R)
    (b : ℝ) (hAb : ∀ ω, 0 ≤ A (τ ω).toNNReal ω ∧ A (τ ω).toNNReal ω ≤ b) :
    Integrable (fun ω => (M (τ ω).toNNReal ω)^2) P ∧
      (∫ ω, (M (τ ω).toNNReal ω)^2 ∂P) ≤ b := by
  let Q (t : ℝ≥0) (ω : Ω) := (M t ω)^2-A t ω
  have hcQ : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) :=
    Filter.Eventually.of_forall (fun ω => ((hMC ω).pow 2).sub (hAC ω))
  obtain ⟨hQτ,hEQτ⟩ := continuousBoundedStopping_integral P F Q hQ hcQ τ hτ R hb
  have hzero : Q 0=(fun _ : Ω => (0 : ℝ)) := by
    funext ω
    simp only [Q,hM0,hA0,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero]
  rw [hzero,integral_zero] at hEQτ
  have hmA (t : ℝ≥0) : Measurable (A t) := (hA t).measurable.mono (F.le t) le_rfl
  have hAjoint := itoSource_rightContinuous_joint_measurable A hmA
    (fun ω => (hAC ω).isRightContinuous) id measurable_id
  have hτm : Measurable (fun ω => (τ ω).toNNReal) := ENNReal.measurable_toNNReal.comp hτ.measurable'
  have hp : Measurable (fun ω => ((τ ω).toNNReal,ω)) := hτm.prodMk measurable_id
  have hAτm := hAjoint.comp hp
  have hAτ : Integrable (fun ω => A (τ ω).toNNReal ω) P := by
    apply Integrable.mono' (integrable_const b) hAτm.aestronglyMeasurable
    filter_upwards with ω
    change ‖A (τ ω).toNNReal ω‖ ≤ b
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hAb ω).1] using (hAb ω).2
  have hS : Integrable (fun ω => (M (τ ω).toNNReal ω)^2) P := by
    convert hQτ.add hAτ using 1
    funext ω
    change (M (τ ω).toNNReal ω)^2=(M (τ ω).toNNReal ω)^2-A (τ ω).toNNReal ω+A (τ ω).toNNReal ω
    ring
  refine ⟨hS,?_⟩
  calc
    _ = (∫ ω, Q (τ ω).toNNReal ω ∂P)+(∫ ω, A (τ ω).toNNReal ω ∂P) := by
      rw [← integral_add hQτ hAτ]
      apply integral_congr_ae
      filter_upwards with ω
      change (M (τ ω).toNNReal ω)^2=(M (τ ω).toNNReal ω)^2-A (τ ω).toNNReal ω+A (τ ω).toNNReal ω
      ring
    _ = ∫ ω, A (τ ω).toNNReal ω ∂P := by rw [hEQτ,zero_add]
    _ ≤ ∫ _ : Ω, b ∂P := integral_mono hAτ (integrable_const b) (fun ω => (hAb ω).2)
    _ = b := by simp

end
end ProSto.Brownian
