import ProSto.Gaussian.MaxwellContinuousDensityInvariant
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The radial logarithmic profile from an invariant smooth density

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 406–412. Starting from
invariance of the law, construct `g(r) = log(f(√r • e))` along a unit ray.
Isometries act transitively on spheres (a reflection suffices), giving
`log(f(x)) = g(‖x‖²)`. The profile is continuous at nonnegative radii and
smooth on positive radii, exactly as used in the source calculus argument.
-/

open MeasureTheory
open scoped ContDiff

namespace ProSto.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A strictly positive smooth density of an isometry-invariant law has the
radial log representation and profile regularity asserted in Maxwell's proof.
The nontrivial-space assumption follows from the source's `n ≥ 2`. -/
theorem maxwell_density_radial_log_profile
    (μ : Measure E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf_pos : ∀ x, 0 < f x)
    (hDensity : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hInvariant : ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ici 0) ∧
      (∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ g r) ∧
      ∀ x : E, Real.log (f x) = g (‖x‖ ^ 2) := by
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) (by norm_num : (0 : ℝ) ≤ 1)
  let g : ℝ → ℝ := fun r => Real.log (f (Real.sqrt r • e))
  have hlog : ContDiff ℝ ∞ (fun x => Real.log (f x)) :=
    hf.log (fun x => ne_of_gt (hf_pos x))
  have hgcont : Continuous g := by
    exact hlog.continuous.comp (Real.continuous_sqrt.smul continuous_const)
  refine ⟨g, hgcont.continuousOn, ?_, ?_⟩
  · intro r hr
    have hRay : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt t • e) r :=
      (Real.contDiffAt_sqrt (ne_of_gt hr)).smul contDiffAt_const
    exact hlog.contDiffAt.comp r hRay
  · intro x
    have hNorm : ‖x‖ = ‖Real.sqrt (‖x‖ ^ 2) • e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), he,
        mul_one, Real.sqrt_sq (norm_nonneg _)]
    let U := (Submodule.span ℝ {x - Real.sqrt (‖x‖ ^ 2) • e})ᗮ.reflection
    have hUx : U x = Real.sqrt (‖x‖ ^ 2) • e := Submodule.reflection_sub hNorm
    have hSym := maxwell_continuous_density_invariant μ f hf.continuous
      (fun z => le_of_lt (hf_pos z)) hDensity U (hInvariant U) x
    rw [hUx] at hSym
    exact congrArg Real.log hSym.symm

end
end ProSto.Gaussian
