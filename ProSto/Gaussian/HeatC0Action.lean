import ProSto.Gaussian.HeatC0Translation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual heat convolution as a positive contraction on C₀. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Translate_integrable {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n) :
    Integrable (fun y => heatC0Translate y f) (sourceHeatLaw n t) := by
  exact (integrable_const ‖f‖).mono' (heatC0Translate_continuous f).aestronglyMeasurable
    (.of_forall fun y => heatC0Translate_norm_le y f)

def heatC0Action {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n) : HeatC0Space n :=
  ∫ y, heatC0Translate y f ∂sourceHeatLaw n t

theorem heatC0Action_apply {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n)
    (x : HeatGeneratorSpace n) : heatC0Action t f x = sourceHeatTestAction n t f x := by
  exact ((heatC0Eval x).integral_comp_comm (heatC0Translate_integrable t f)).symm

theorem heatC0Action_norm_le {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n) :
    ‖heatC0Action t f‖ ≤ ‖f‖ := by
  simpa [heatC0Action] using norm_integral_le_of_norm_le_const
    (μ := sourceHeatLaw n t) (.of_forall fun y => heatC0Translate_norm_le y f)

def heatC0Operator (n : ℕ) (t : ℝ≥0) : HeatC0Space n →L[ℝ] HeatC0Space n :=
  LinearMap.mkContinuous
    { toFun := heatC0Action t
      map_add' := by
        intro f g
        apply ZeroAtInftyContinuousMap.ext
        intro x
        simp only [heatC0Action_apply,ZeroAtInftyContinuousMap.add_apply,sourceHeatTestAction]
        exact integral_add
          (sourceHeatTest_integrable n t (map_continuous f) (heatC0_apply_norm_le f) x)
          (sourceHeatTest_integrable n t (map_continuous g) (heatC0_apply_norm_le g) x)
      map_smul' := by
        intro a f
        apply ZeroAtInftyContinuousMap.ext
        intro x
        simp only [heatC0Action_apply,ZeroAtInftyContinuousMap.smul_apply,sourceHeatTestAction]
        exact integral_smul a _ }
    1 (fun f => by simpa using heatC0Action_norm_le t f)

@[simp] theorem heatC0Operator_apply {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n) :
    heatC0Operator n t f = heatC0Action t f := rfl

theorem heatC0Operator_contracts (n : ℕ) (t : ℝ≥0) : ‖heatC0Operator n t‖ ≤ 1 := by
  apply (heatC0Operator n t).opNorm_le_bound (by norm_num)
  intro f
  simpa using heatC0Action_norm_le t f

theorem heatC0Operator_positive {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n)
    (hf : ∀ x, 0 ≤ f x) (x : HeatGeneratorSpace n) : 0 ≤ heatC0Operator n t f x := by
  rw [heatC0Operator_apply,heatC0Action_apply,sourceHeatTestAction]
  exact integral_nonneg (fun y => hf (x+y))

theorem heatC0Operator_zero (n : ℕ) : heatC0Operator n 0 = ContinuousLinearMap.id ℝ _ := by
  ext f x
  exact (heatC0Action_apply 0 f x).trans (sourceHeatTestAction_zero n f x)

theorem heatC0Operator_semigroup (n : ℕ) (s t : ℝ≥0) :
    heatC0Operator n (s+t) = (heatC0Operator n s).comp (heatC0Operator n t) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply,heatC0Operator_apply,heatC0Action_apply]
  rw [sourceHeatTestAction_semigroup n s t (map_continuous f) (heatC0_apply_norm_le f)]
  congr 1
  funext z
  exact (heatC0Action_apply t f z).symm

end ProSto.Gaussian
