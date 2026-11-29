import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Prod

/-!
# Product structure under independent Gaussian smoothing

Source: `ch-gaussiennes.tex:435–440`. The convolution of two finite product
laws on `ℝⁿ` is again a product law, with coordinate marginals given by the
one-dimensional convolutions. This is the measure-level form of summing
independent coordinates of the input and Gaussian noise.
-/

open MeasureTheory

namespace ProSto.Gaussian

/-- Convolution of two finite-coordinate product measures factors into the
product of the coordinatewise convolutions. -/
theorem pi_conv_pi_eq_pi_coordinatewise_conv
    {ι : Type*} [Fintype ι]
    (μ ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ).conv (Measure.pi ν) =
      Measure.pi (fun i => (μ i).conv (ν i)) := by
  classical
  let μν : ι → Measure (ℝ × ℝ) := fun i => (μ i).prod (ν i)
  let addCoord : (∀ i : ι, ℝ × ℝ) → (∀ i : ι, ℝ) :=
    fun x i => (x i).1 + (x i).2
  have hArrow := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ ν
  have hMap :
      ((Measure.pi μ).prod (Measure.pi ν)).map
          (fun p : (∀ i, ℝ) × (∀ i, ℝ) => p.1 + p.2) =
        (Measure.pi μν).map addCoord := by
    rw [← hArrow.map_eq]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hPiMap :
      (Measure.pi μν).map addCoord =
        Measure.pi (fun i => (μν i).map (fun p : ℝ × ℝ => p.1 + p.2)) := by
    simpa [addCoord, μν] using
      (Measure.pi_map_pi (μ := μν)
        (f := fun (_ : ι) (p : ℝ × ℝ) => p.1 + p.2)
        (fun _ => by fun_prop))
  calc
    (Measure.pi μ).conv (Measure.pi ν) =
        ((Measure.pi μ).prod (Measure.pi ν)).map
          (fun p : (∀ i, ℝ) × (∀ i, ℝ) => p.1 + p.2) := rfl
    _ = (Measure.pi μν).map addCoord := hMap
    _ = Measure.pi (fun i => (μν i).map (fun p : ℝ × ℝ => p.1 + p.2)) := hPiMap
    _ = Measure.pi (fun i => (μ i).conv (ν i)) := by
      simp [μν, Measure.conv]

end ProSto.Gaussian
