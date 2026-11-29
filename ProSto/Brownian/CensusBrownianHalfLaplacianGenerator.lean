import ProSto.Gaussian.SourceCanonicalHeatGenerator
import Mathlib.Probability.BrownianMotion.Basic

/-! Census exhaustiveness item `cx-markov-a:L1470-L1478`, source
`ch-markov.tex` lines 1473–1477 (v2): "... la solution de Kakutani fait alors
intervenir le mouvement brownien, dont le générateur est ½Δ".

Checkable mathematical fact of the remark: the generator of the
`d`-dimensional Brownian motion (coordinates `d` real Brownian motions,
independent at each time) started at `x` is `½Δ` on the classical test domain
of compactly supported `C²` functions: the map `t ↦ 𝔼(f(x + B_t))` has right
derivative `½ Δf(x)` at `t = 0`. The proof identifies the law of `B_t` with the
heat law `N(0, t I)` and applies the accepted heat-generator endpoint
`ProSto.Gaussian.heat_observations_generator_right_derivative`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology Laplacian
noncomputable section
namespace ProSto.Brownian

/-- The product of `d` centred real Gaussian laws of variance `t`, seen in
Euclidean space, is the heat law `N(0, t I)`. -/
theorem census_pi_gaussianReal_eq_multivariateGaussian (d : ℕ) (t : ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 t)).map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [← ProSto.Gaussian.sourceHeatLaw_eq_multivariateGaussian]
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d))
  ext x
  rw [ProSto.Gaussian.sourceHeatLaw_charFun]
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum, ← Complex.ofReal_pow,
    EuclideanSpace.real_norm_sq_eq]
  congr 1
  push_cast
  simp [Finset.sum_div, neg_div, Finset.mul_sum, mul_comm]

/-- The Brownian motion of `ℝ^d` has generator `½Δ`: for `d` real Brownian
motions `Bⁱ` independent at each time, every compactly supported `C²` test `f`
and every starting point `x`, `t ↦ 𝔼 f(x + B_t)` has right derivative
`½ Δf(x)` at `0`. -/
theorem census_brownian_generator_half_laplacian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) Q) (hI : ∀ t, iIndepFun (fun i => B i t) Q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt
      (fun s : ℝ => ∫ ω, f (x + WithLp.toLp 2 (fun i => B i s.toNNReal ω)) ∂Q)
      ((1 / 2 : ℝ) * (Δ f) x) (Ici 0) 0 := by
  have hlaw (t : ℝ≥0) : HasLaw (fun ω => WithLp.toLp 2 (fun i => B i t ω))
      (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) Q := by
    have hraw := (hI t).hasLaw_pi (μ := fun _ => gaussianReal 0 t)
      (fun i => (hB i).toIsPreBrownianReal.hasLaw_eval t)
    have ht : HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (Measure.pi (fun _ : Fin d => gaussianReal 0 t)) :=
      ⟨by fun_prop, census_pi_gaussianReal_eq_multivariateGaussian d t⟩
    exact ht.comp hraw
  exact ProSto.Gaussian.heat_observations_generator_right_derivative (fun _ => Q)
    (fun t ω => WithLp.toLp 2 (fun i => B i t ω)) hlaw hf hc x

end ProSto.Brownian
