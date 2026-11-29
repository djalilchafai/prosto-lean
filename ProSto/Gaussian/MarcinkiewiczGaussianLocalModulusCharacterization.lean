import ProSto.Gaussian.MarcinkiewiczGaussianPolynomialCharacteristic
import ProSto.Gaussian.CramerGaussianIndependentSummands

/-!
Local polynomial logarithmic-modulus characterization on an arbitrary original
probability law on ℝ. All moments and analytic extensions are derived from
the primitive local data. Cramér decomposition is applied to the actual two
independent coordinates after their difference law has been proved Gaussian.
Dirac laws and nonzero Gaussian means are included.

This is the probability-characterization prerequisite for the Darmois source
statement `ch-gaussiennes.tex:393–399`, not the full linear-form theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_local_polynomial_modulus_isGaussian
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) :
    IsGaussian μ := by
  let ν := marcinkiewiczGaussian_symmetrizedLaw μ
  haveI : IsGaussian ν := by
    apply marcinkiewiczGaussian_local_polynomial_charFun_isGaussian ν (Polynomial.C 2 * p)
    simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      marcinkiewiczGaussian_symmetrized_local_polynomial_charFun μ p hp
  have hLaw : HasLaw (fun ω : ℝ × ℝ ↦ ω.1-ω.2) ν (μ.prod μ) := ⟨by fun_prop, rfl⟩
  have hD : HasGaussianLaw (fun ω : ℝ × ℝ ↦ ω.1-ω.2) (μ.prod μ) := hLaw.hasGaussianLaw
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) :=
    indepFun_prod measurable_id measurable_id
  have hi' := hi.comp measurable_id measurable_neg
  have hX : AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) (μ.prod μ) := measurable_fst.aemeasurable
  have hY : AEMeasurable (fun ω : ℝ × ℝ ↦ -ω.2) (μ.prod μ) := by fun_prop
  have hS : HasGaussianLaw (fun ω : ℝ × ℝ ↦ ω.1 + -ω.2) (μ.prod μ) := by
    simpa only [sub_eq_add_neg] using hD
  have hG := (cramerGaussian_independent_summands hX hY hi' hS).1
  simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hG.isGaussian_map

theorem marcinkiewiczGaussian_local_logModulus_polynomial
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (c : Fin (d+1) → ℝ)
    (hlocal : ∀ t : ℝ, |t| < ε → Real.log ‖charFun μ t‖ =
      ∑ i : Fin (d+1), c i * t ^ (i : ℕ)) : IsGaussian μ := by
  let p : Polynomial ℝ := ∑ i : Fin (d+1), Polynomial.monomial (i : ℕ) (c i)
  have heval (t : ℝ) : p.eval t = ∑ i : Fin (d+1), c i*t^(i : ℕ) := by
    change (Polynomial.evalRingHom t) (∑ i : Fin (d+1), Polynomial.monomial (i : ℕ) (c i)) = _
    rw [map_sum]
    simp
  apply marcinkiewiczGaussian_local_polynomial_modulus_isGaussian μ p
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  rw [heval]
  exact hlocal t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)

theorem marcinkiewiczGaussian_local_logModulus_polynomial_exists
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlocal : ∃ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ c : Fin (d+1) → ℝ,
      ∀ t : ℝ, |t| < ε → Real.log ‖charFun μ t‖ =
        ∑ i : Fin (d+1), c i * t ^ (i : ℕ)) : IsGaussian μ := by
  obtain ⟨d, ε, hε, c, hc⟩ := hlocal
  exact marcinkiewiczGaussian_local_logModulus_polynomial μ d ε hε c hc

end ProSto.Gaussian
