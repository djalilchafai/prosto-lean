import ProSto.Gaussian.HeatC0HessianTests

/-! The Taylor remainder as an actual C₀-valued integral, enabling a uniform
rather than pointwise dominated-convergence argument. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

@[irreducible] def heatC0TaylorRemainder {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (t : ℝ≥0) (z : HeatGeneratorSpace n) : HeatC0Space n :=
  ∫ s in (0:ℝ)..1, (1-s) • heatC0Translate (s • (Real.sqrt (t:ℝ) • z)) (heatC0SecondTest hf z)

theorem heatC0TaylorIntegrand_continuous {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) :
    Continuous (fun q : (ℝ≥0 × HeatGeneratorSpace n) × ℝ =>
      (1-q.2) • heatC0Translate (q.2 • (Real.sqrt (q.1.1:ℝ) • q.1.2)) (heatC0SecondTest hf q.1.2)) := by
  have hk : Continuous (fun q : (ℝ≥0 × HeatGeneratorSpace n) × ℝ => heatC0SecondTest hf q.1.2) :=
    (heatC0SecondTest_continuous hf).comp (continuous_fst.snd)
  have hy : Continuous (fun q : (ℝ≥0 × HeatGeneratorSpace n) × ℝ =>
      q.2 • (Real.sqrt (q.1.1:ℝ) • q.1.2)) := by fun_prop
  exact (continuous_const.sub continuous_snd).smul
    ((heatC0Translate_jointContinuous n).comp (hy.prodMk hk))

theorem heatC0TaylorRemainder_continuous {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) :
    Continuous (fun p : ℝ≥0 × HeatGeneratorSpace n => heatC0TaylorRemainder hf p.1 p.2) := by
  unfold heatC0TaylorRemainder
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (heatC0TaylorIntegrand_continuous hf) 0 1

theorem heatC0TaylorRemainder_apply {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (t : ℝ≥0) (z x : HeatGeneratorSpace n) :
    heatC0TaylorRemainder hf t z x =
      sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z := by
  have hc : Continuous (fun s : ℝ => (1-s) • heatC0Translate
      (s • (Real.sqrt (t:ℝ) • z)) (heatC0SecondTest hf z)) := by
    have hp : Continuous (fun s : ℝ => ((t,z),s)) := by fun_prop
    have hh := (heatC0TaylorIntegrand_continuous hf).comp hp
    exact hh
  have he := (heatC0Eval x).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  change heatC0Eval x (heatC0TaylorRemainder hf t z) = _
  unfold heatC0TaylorRemainder
  rw [← he]
  rfl

theorem heatC0TaylorRemainder_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C) (t : ℝ≥0) (z : HeatGeneratorSpace n) :
    ‖heatC0TaylorRemainder hf t z‖ ≤ C*‖z‖^2 := by
  apply heatC0_norm_le (by positivity)
  intro x
  rw [heatC0TaylorRemainder_apply]
  exact sourceHeatTaylorRemainder_bound hC0 hC x _ z

theorem heatC0TaylorRemainder_integrable {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (t : ℝ≥0) :
    Integrable (heatC0TaylorRemainder hf t) (stdGaussian (HeatGeneratorSpace n)) := by
  obtain ⟨C,hC0,hC⟩ := sourceHeatHessian_bounded hf
  have hp : Continuous (fun z : HeatGeneratorSpace n => (t,z)) := by fun_prop
  have hc : Continuous (heatC0TaylorRemainder hf t) :=
    (heatC0TaylorRemainder_continuous hf).comp hp
  exact ((sourceHeatGaussian_norm_sq_integrable n).const_mul C).mono'
    hc.aestronglyMeasurable (.of_forall fun z => heatC0TaylorRemainder_bound hf hC0 hC t z)

end ProSto.Gaussian
