import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! A row-indexed product of standard Gaussian vectors has the product law on
its scalar coordinates. This records the full array law, not only marginals. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace ProSto.Gaussian

variable (d : ℕ)

abbrev GaussianArrayState := EuclideanSpace ℝ (Fin d)

def gaussianArrayCoordinates (ω : ℕ → GaussianArrayState d) :
    ℕ → Fin d → ℝ := fun n i => (ω n).ofLp i

def gaussianArrayPairCoordinates (ω : ℕ → GaussianArrayState d) :
    ℕ × Fin d → ℝ := fun p => (ω p.1).ofLp p.2

theorem measurable_gaussianArrayCoordinates : Measurable (gaussianArrayCoordinates d) := by
  change Measurable (fun ω : ℕ → GaussianArrayState d =>
    fun n : ℕ => fun i : Fin d => (ω n).ofLp i)
  fun_prop

theorem stdGaussian_ofLp_map :
    (stdGaussian (GaussianArrayState d)).map
      (fun x => x.ofLp : GaussianArrayState d → Fin d → ℝ) =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian (ι := Fin d)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (fun x : GaussianArrayState d => x.ofLp) ∘ WithLp.toLp 2 = id by
    funext x
    exact WithLp.ofLp_toLp 2 x]
  rw [Measure.map_id]

theorem gaussianArrayCoordinates_law :
    (Measure.infinitePi (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
      (gaussianArrayCoordinates d) =
      Measure.infinitePi (fun _ : ℕ => Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  change (Measure.infinitePi (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
      (fun ω n i => (ω n).ofLp i) = _
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => stdGaussian (GaussianArrayState d))
      (f := fun _ x => x.ofLp) (hf := fun _ => by fun_prop)]
  simp_rw [stdGaussian_ofLp_map]

theorem gaussianArrayPairCoordinates_law :
    (Measure.infinitePi (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
      (gaussianArrayPairCoordinates d) =
      Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1) := by
  change (Measure.infinitePi (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
      ((MeasurableEquiv.curry ℕ (Fin d) ℝ).symm ∘ gaussianArrayCoordinates d) = _
  rw [← Measure.map_map (by fun_prop) (measurable_gaussianArrayCoordinates d),
    gaussianArrayCoordinates_law]
  rw [← Measure.infinitePi_eq_pi (μ := fun _ : Fin d => gaussianReal 0 1)]
  exact Measure.infinitePi_map_curry_symm (fun _ _ => gaussianReal 0 1)

end ProSto.Gaussian
