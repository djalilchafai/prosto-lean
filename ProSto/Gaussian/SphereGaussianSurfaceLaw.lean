import ProSto.Gaussian.SphereGaussianRadialLaw
import ProSto.Gaussian.MaxwellOriginalLawRecovery
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The actual standard Gaussian direction is uniform surface measure, proved
from its radial density and polar integration. The sphere of radius sqrt n is
represented in the ambient Euclidean space. At n=0 its law is the point mass
at the unique zero vector. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

def sphereGaussianScaledDirection (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := Real.sqrt n • sphereGaussianDirection x

theorem sphereGaussianScaledDirection_measurable (n : ℕ) :
    Measurable (sphereGaussianScaledDirection n) := by
  unfold sphereGaussianScaledDirection
  exact (show Measurable (fun _ : EuclideanSpace ℝ (Fin n) => Real.sqrt (n : ℝ)) from
    measurable_const).smul (sphereGaussianDirection_measurable (E := EuclideanSpace ℝ (Fin n)))

def sphereGaussianSurfaceLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  if n = 0 then Measure.dirac 0 else
    (sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))).map (fun x => Real.sqrt n • x)

theorem sphereGaussian_standard_direction_law (n : ℕ) [NeZero n] :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map sphereGaussianDirection =
      sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n)) := by
  let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal
    (((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (-r ^ 2 / 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hden : stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun x => f ‖x‖) := by
    simpa [maxwellGaussianProductEuclidean, map_pi_eq_stdGaussian, f] using
      maxwellGaussianProductEuclidean_density n 1 one_ne_zero
  have : IsProbabilityMeasure (volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) => f ‖x‖)) :=
    hden ▸ inferInstance
  rw [hden]
  exact sphereGaussian_radial_direction_law f hf

theorem sphereGaussian_scaled_direction_law (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (sphereGaussianScaledDirection n) =
      sphereGaussianSurfaceLaw n := by
  by_cases hn : n = 0
  · subst n
    have hf : sphereGaussianScaledDirection 0 = fun _ => 0 := by
      funext x
      simp [sphereGaussianScaledDirection]
    rw [hf]
    simp [sphereGaussianSurfaceLaw]
  · have : NeZero n := ⟨hn⟩
    rw [sphereGaussianSurfaceLaw, ite_eq_right hn, ← sphereGaussian_standard_direction_law n,
      Measure.map_map (by fun_prop) sphereGaussianDirection_measurable]
    rfl

instance sphereGaussianSurfaceLaw_probability (n : ℕ) :
    IsProbabilityMeasure (sphereGaussianSurfaceLaw n) := by
  rw [← sphereGaussian_scaled_direction_law n]
  apply (Measure.isProbabilityMeasure_map_iff (show AEMeasurable
      (sphereGaussianScaledDirection n) (stdGaussian (EuclideanSpace ℝ (Fin n))) by
    exact (sphereGaussianScaledDirection_measurable n).aemeasurable)).2
  infer_instance

end ProSto.Gaussian
