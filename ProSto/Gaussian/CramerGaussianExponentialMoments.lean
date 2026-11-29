import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF

/-!
Exponential integrability forced by an independent Gaussian sum.  This is a
prerequisite for Cramér's decomposition theorem, not that theorem itself.
All statements concern the original probability space and permit AE-measurable
representatives.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cramerGaussian_sum_hasLaw
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    HasLaw (fun ω ↦ X ω + Y ω)
      (gaussianReal (∫ ω, X ω + Y ω ∂P)
        (Var[fun ω ↦ X ω + Y ω; P]).toNNReal) P :=
  ⟨hS.aemeasurable, hS.map_eq_gaussianReal⟩

theorem cramerGaussian_sum_integrable_exp
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (X ω + Y ω))) P := by
  exact (cramerGaussian_sum_hasLaw hS).integrable_comp
    (integrable_exp_mul_gaussianReal t)

theorem cramerGaussian_left_integrable_exp
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  have hE := hXY.comp (show Measurable (fun x : ℝ ↦ Real.exp (t * x)) by fun_prop)
    (show Measurable (fun y : ℝ ↦ Real.exp (t * y)) by fun_prop)
  have hprod : Integrable
      (fun ω ↦ Real.exp (t * X ω) * Real.exp (t * Y ω)) P := by
    simpa only [mul_add, Real.exp_add] using cramerGaussian_sum_integrable_exp hS t
  refine hE.integrable_left_of_integrable_op (fun a b : ℝ ↦ a * b) 1 (by norm_num)
    (by intro a b; simp [enorm_mul]) hprod ?_ ?_ ?_
  · exact (hX.const_mul t).exp.aestronglyMeasurable
  · exact (hY.const_mul t).exp.aestronglyMeasurable
  · intro hz
    have hh : ∀ᵐ ω ∂P, False := hz.mono fun ω hω ↦ (Real.exp_ne_zero _) hω
    exact (IsProbabilityMeasure.ne_zero P) (by simpa using hh)

theorem cramerGaussian_right_integrable_exp
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  exact cramerGaussian_left_integrable_exp hY hX hXY.symm
    (by simpa only [add_comm] using hS) t

theorem cramerGaussian_integrableExpSet
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    integrableExpSet X P = Set.univ ∧ integrableExpSet Y P = Set.univ := by
  constructor
  · ext t
    simp only [Set.mem_univ, iff_true]
    exact cramerGaussian_left_integrable_exp hX hY hXY hS t
  · ext t
    simp only [Set.mem_univ, iff_true]
    exact cramerGaussian_right_integrable_exp hX hY hXY hS t

theorem cramerGaussian_summands_memLp
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (p : ℝ≥0) :
    MemLp X p P ∧ MemLp Y p P := by
  obtain ⟨hL, hR⟩ := cramerGaussian_integrableExpSet hX hY hXY hS
  exact ⟨memLp_of_mem_interior_integrableExpSet (by simp [hL]) p,
    memLp_of_mem_interior_integrableExpSet (by simp [hR]) p⟩

theorem cramerGaussian_complexMGF_entire
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    (∀ z : ℂ, AnalyticAt ℂ (complexMGF X P) z) ∧
      (∀ z : ℂ, AnalyticAt ℂ (complexMGF Y P) z) := by
  obtain ⟨hL, hR⟩ := cramerGaussian_integrableExpSet hX hY hXY hS
  exact ⟨fun z ↦ analyticAt_complexMGF (by simp [hL]),
    fun z ↦ analyticAt_complexMGF (by simp [hR])⟩

end ProSto.Gaussian
