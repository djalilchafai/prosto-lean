import ProSto.Gaussian.MaxwellGaussianQuadraticDerivatives
import ProSto.Gaussian.MaxwellSmoothingIteratedDifferentiation
import ProSto.Gaussian.MaxwellSmoothingDifferentiation

/-!
# Smooth Gaussian convolution against any finite measure

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 427–433. The concrete Gaussian
jet bounds give constant integrable majorants at every order, and the generic
iterated differentiation theorem then proves the smoothing integral is smooth.
-/

open MeasureTheory Filter
open scoped Topology ContDiff

namespace ProSto.Gaussian

noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Gaussian smoothing of a finite measure has derivatives of every order,
without any moment hypothesis on the measurable shift. -/
theorem maxwellGaussian_integral_contDiff
    (h : α → E) (hh : Measurable h) :
    ContDiff ℝ ∞ (fun x : E => ∫ a, maxwellGaussianKernel (x - h a) ∂μ) := by
  let g : E → ℝ := Real.exp ∘ maxwellGaussianExponent
  have hg : ContDiff ℝ ⊤ g :=
    (Real.contDiff_exp : ContDiff ℝ ⊤ Real.exp).comp maxwellGaussianExponent_contDiff
  let F : ∀ n, E → α → MaxwellMulti E ℝ n :=
    fun n x a => iteratedFDeriv ℝ n g (x - h a)
  let D : ∀ n, E → α → E →L[ℝ] MaxwellMulti E ℝ n :=
    fun n x a => fderiv ℝ (iteratedFDeriv ℝ n g) (x - h a)
  choose C hC using (fun n => maxwellGaussian_exp_iteratedFDeriv_globally_bounded (E := E) n)
  have hFmeas : ∀ n x, AEStronglyMeasurable (F n x) μ := by
    intro n x
    have hc := hg.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ⊤)
    exact hc.comp_aestronglyMeasurable (measurable_const.sub hh).aestronglyMeasurable
  have hDmeas : ∀ n x, AEStronglyMeasurable (D n x) μ := by
    intro n x
    have hc : Continuous (fderiv ℝ (iteratedFDeriv ℝ n g)) := by
      rw [fderiv_iteratedFDeriv]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => E) ℝ).continuous.comp
        (hg.continuous_iteratedFDeriv (by simp))
    exact hc.comp_aestronglyMeasurable (measurable_const.sub hh).aestronglyMeasurable
  have hDderiv : ∀ n a x, HasFDerivAt (fun z => F n z a) (D n x a) x := by
    intro n a x
    have hd := (hg.differentiable_iteratedFDeriv (by simp : (n : ℕ∞ω) < ⊤))
    convert (hd (x - h a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (h a)) using 1 <;> simp [F, D, Function.comp_def]
  have hDCurry : ∀ n x a,
      D n x a = maxwellCurryLeft E ℝ n (F (n + 1) x a) := by
    intro n x a
    rfl
  have hDnorm : ∀ n x a, ‖D n x a‖ ≤ C (n + 1) := by
    intro n x a
    dsimp [D]
    rw [norm_fderiv_iteratedFDeriv]
    exact hC (n + 1) (x - h a)
  have hSmooth := contDiff_infty_integral_of_iterated_fderiv F D (fun n _ => C n)
    hFmeas (fun n x a => hC n (x - h a))
    (fun n => integrable_const (C n)) hDmeas hDnorm hDderiv hDCurry
  let L := (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hFinal := hSmooth.continuousLinearMap_comp L
  convert hFinal using 1
  funext x
  have hInt : Integrable (F 0 x) μ :=
    (integrable_const (C 0)).mono' (hFmeas 0 x)
      (Filter.Eventually.of_forall (fun a => hC 0 (x - h a)))
  rw [← L.integral_comp_comm hInt]
  rfl

/-- Spatial scaling and normalization preserve smoothness. Taking `s = ε⁻¹`
and the Gaussian normalizing constant gives the smoothing density in Maxwell's
proof for every `ε > 0`. -/
theorem maxwellGaussian_scaled_integral_contDiff
    (h : α → E) (hh : Measurable h) (s c : ℝ) :
    ContDiff ℝ ∞ (fun x : E =>
      ∫ a, c * maxwellGaussianKernel (s • (x - h a)) ∂μ) := by
  have hscaled := maxwellGaussian_integral_contDiff (μ := μ) (fun a => s • h a)
    (measurable_const.smul hh)
  have hcompose := hscaled.comp ((contDiff_id : ContDiff ℝ ∞ (fun x : E => x)).const_smul s)
  have hmul := (contDiff_const (c := c)).mul hcompose
  convert hmul using 1
  funext x
  dsimp only [Function.comp_def, id_eq]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [smul_sub]

end
end ProSto.Gaussian
