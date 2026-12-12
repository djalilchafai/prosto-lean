import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Primitive local polynomial logarithmic-modulus data and its elementary
consequences. This file does not assert the Marcinkiewicz characterization.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace ProSto.Gaussian

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem marcinkiewiczGaussian_charFun_locally_nonzero :
    ∀ᶠ t : ℝ in 𝓝 0, charFun μ t ≠ 0 :=
  continuous_charFun.continuousAt.eventually_ne (by simp)

theorem marcinkiewiczGaussian_local_modulus_exponential
    (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖charFun μ t‖ = Real.exp (p.eval t) := by
  filter_upwards [hp, marcinkiewiczGaussian_charFun_locally_nonzero μ] with t ht hn
  rw [← ht, Real.exp_log (norm_pos_iff.mpr hn)]

theorem marcinkiewiczGaussian_local_polynomial_zero
    (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    p.eval 0 = 0 := by
  have hh := hp.self_of_nhds
  simpa using hh.symm

theorem marcinkiewiczGaussian_local_polynomial_nonpos
    (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    ∀ᶠ t : ℝ in 𝓝 0, p.eval t ≤ 0 := by
  filter_upwards [hp] with t ht
  rw [← ht]
  exact Real.log_nonpos (norm_nonneg _) (norm_charFun_le_one t)

theorem marcinkiewiczGaussian_local_polynomial_even
    (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    ∀ t : ℝ, p.eval (-t) = p.eval t := by
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ (-t)‖ = p.eval (-t) :=
    (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
      simpa using continuous_neg.tendsto (0 : ℝ)).eventually hp
  have he : ∀ᶠ t : ℝ in 𝓝 0, p.eval (-t) = p.eval t := by
    filter_upwards [hp, hneg] with t ht hn
    rw [← hn, ← ht, charFun_neg]
    simp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  have hpoly : p.comp (-Polynomial.X) = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (show -r < r by linarith)).mono
    intro t ht
    simp only [mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht
  intro t
  have ht := congrArg (Polynomial.eval t) hpoly
  simpa using ht

noncomputable def marcinkiewiczGaussian_symmetrizedLaw : Measure ℝ :=
  (μ.prod μ).map (fun ω : ℝ × ℝ ↦ ω.1 - ω.2)

instance : IsProbabilityMeasure (marcinkiewiczGaussian_symmetrizedLaw μ) := by
  unfold marcinkiewiczGaussian_symmetrizedLaw
  infer_instance

theorem marcinkiewiczGaussian_symmetrized_charFun (t : ℝ) :
    charFun (marcinkiewiczGaussian_symmetrizedLaw μ) t =
      (‖charFun μ t‖ ^ 2 : ℝ) := by
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) :=
    indepFun_prod measurable_id measurable_id
  have hi' := hi.comp measurable_id measurable_neg
  have h := congrFun (hi'.charFun_map_fun_add_eq_mul
    measurable_fst.aemeasurable (measurable_neg.comp measurable_snd).aemeasurable) t
  change charFun ((μ.prod μ).map (fun ω : ℝ × ℝ ↦ ω.1 + -ω.2)) t = _ at h
  have hn : charFun ((μ.prod μ).map (fun ω : ℝ × ℝ ↦ -ω.2)) t =
      star (charFun μ t) := by
    simpa using charFun_map_mul_comp (μ := μ.prod μ)
      (f := (Prod.snd : ℝ × ℝ → ℝ)) measurable_snd.aemeasurable (-1) t
  simp only [Pi.mul_apply, Measure.map_fst_prod, measure_univ, one_smul] at h
  dsimp only [Function.comp_def] at h
  rw [hn] at h
  simpa [marcinkiewiczGaussian_symmetrizedLaw, sub_eq_add_neg,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using h

theorem marcinkiewiczGaussian_symmetrized_local_polynomial_charFun
    (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    ∀ᶠ t : ℝ in 𝓝 0,
      charFun (marcinkiewiczGaussian_symmetrizedLaw μ) t =
        Complex.exp ((2 * p.eval t : ℝ) : ℂ) := by
  filter_upwards [marcinkiewiczGaussian_local_modulus_exponential μ p hp] with t ht
  rw [marcinkiewiczGaussian_symmetrized_charFun, ht]
  norm_cast
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

end ProSto.Gaussian
