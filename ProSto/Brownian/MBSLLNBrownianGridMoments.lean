import ProSto.Brownian.MBSLLNBrownianMeasurableModification
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second moments for measurable Brownian grid coordinates

This is an input to the finite-grid Doob estimate in the proof of `MBSLLN`
(`ch-brownien.tex:868–870`).  It derives integrability and the exact terminal
second moment from the Gaussian marginal, after the coordinatewise measurable
modification. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

theorem brownianModification_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    MemLp (brownianMeasurableModification hB t) 2 P := by
  have hMod := brownianMeasurableModification_isPreBrownian hB
  exact (hMod.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem brownianModification_integrable_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Integrable (fun ω => (brownianMeasurableModification hB t ω) ^ 2) P :=
  (brownianModification_memLp_two hB t).integrable_sq

theorem brownianModification_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, (brownianMeasurableModification hB t ω) ^ 2 ∂P = (t : ℝ) := by
  have hMod := brownianMeasurableModification_isPreBrownian hB
  have hLaw := hMod.hasLaw_eval t
  have hGaussianSecondMoment (v : ℝ≥0) :
      ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    have hVar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
    rw [variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num))] at hVar
    simpa [variance_eq_sub, pow_two, integral_id_gaussianReal] using hVar
  calc
    ∫ ω, (brownianMeasurableModification hB t ω) ^ 2 ∂P =
        ∫ x, x ^ 2 ∂gaussianReal 0 t :=
      hLaw.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    _ = (t : ℝ) := hGaussianSecondMoment t

end ProSto.Brownian
