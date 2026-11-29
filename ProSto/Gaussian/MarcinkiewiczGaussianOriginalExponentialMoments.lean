import ProSto.Gaussian.MarcinkiewiczGaussianExponentialIntegrability
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.ComplexMGF

/-! The original probability law, not only its symmetrization, has all
exponential moments under the primitive local polynomial-modulus condition.
The transfer uses actual independent coordinates of its product measure.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_original_integrable_exp
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c*x)) μ := by
  have hLaw : HasLaw (fun ω : ℝ × ℝ ↦ ω.1-ω.2)
      (marcinkiewiczGaussian_symmetrizedLaw μ) (μ.prod μ) :=
    ⟨by fun_prop, rfl⟩
  have hInt := hLaw.integrable_comp (marcinkiewiczGaussian_symmetrized_integrable_exp μ p hp c)
  have hprod : Integrable (fun ω : ℝ × ℝ ↦ Real.exp (c*ω.1)*Real.exp (-c*ω.2)) (μ.prod μ) := by
    simpa only [Function.comp_def, mul_sub, Real.exp_sub, Real.exp_neg, neg_mul, div_eq_mul_inv]
      using hInt
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) :=
    indepFun_prod measurable_id measurable_id
  have hEi := hi.comp
    (show Measurable (fun x : ℝ ↦ Real.exp (c*x)) by fun_prop)
    (show Measurable (fun x : ℝ ↦ Real.exp (-c*x)) by fun_prop)
  have hleft : Integrable (fun ω : ℝ × ℝ ↦ Real.exp (c*ω.1)) (μ.prod μ) := by
    refine hEi.integrable_left_of_integrable_op (fun a b : ℝ ↦ a*b) 1 (by norm_num)
      (by intro a b; simp [enorm_mul]) hprod (by fun_prop) (by fun_prop) ?_
    intro hz
    have hh : ∀ᵐ ω ∂μ.prod μ, False := hz.mono fun ω hω ↦ (Real.exp_ne_zero _) hω
    exact (IsProbabilityMeasure.ne_zero (μ.prod μ)) (by simpa using hh)
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (c*x)) ((μ.prod μ).map Prod.fst) := by
    fun_prop
  have hmap := (integrable_map_measure hm measurable_fst.aemeasurable).mpr hleft
  simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hmap

theorem marcinkiewiczGaussian_original_integrableExpSet
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    integrableExpSet id μ = Set.univ := by
  ext c
  simp only [Set.mem_univ, iff_true]
  exact marcinkiewiczGaussian_original_integrable_exp μ p hp c

theorem marcinkiewiczGaussian_original_complexMGF_entire
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    ∀ z : ℂ, AnalyticAt ℂ (complexMGF id μ) z := by
  intro z
  exact analyticAt_complexMGF (by simp [marcinkiewiczGaussian_original_integrableExpSet μ p hp])

end ProSto.Gaussian
