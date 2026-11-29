import ProSto.Gaussian.HeatSourceScaling
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! The heat law acts by genuine convolution on bounded continuous tests. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

def sourceHeatTestAction (n : ℕ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, f (x+y) ∂sourceHeatLaw n t

theorem sourceHeatTestAction_zero (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sourceHeatTestAction n 0 f x = f x := by
  simp [sourceHeatTestAction,sourceHeatLaw_zero]

theorem sourceHeatTest_integrable (n : ℕ) (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => f (x+y)) (sourceHeatLaw n t) := by
  exact (integrable_const C).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => hC (x+y)))

theorem sourceHeatTestAction_semigroup (n : ℕ) (s t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    sourceHeatTestAction n (s+t) f x =
      sourceHeatTestAction n s (fun z => sourceHeatTestAction n t f z) x := by
  unfold sourceHeatTestAction
  rw [← sourceHeatLaw_convolution n s t]
  rw [integral_conv]
  · simp only [add_assoc]
  · rw [sourceHeatLaw_convolution n s t]
    exact sourceHeatTest_integrable n (s+t) hf hC x

theorem sourceHeatTestAction_scaled (n : ℕ) (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin n)) :
    sourceHeatTestAction n t f x =
      ∫ z, f (x+Real.sqrt (t:ℝ) • z) ∂stdGaussian _ := by
  unfold sourceHeatTestAction sourceHeatLaw scaledStandardGaussian
  exact integral_map (by fun_prop) (hf.comp (by fun_prop)).aestronglyMeasurable

end ProSto.Gaussian
