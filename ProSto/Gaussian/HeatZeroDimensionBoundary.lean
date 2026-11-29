import ProSto.Gaussian.HeatSourceScaling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Zero-dimensional boundary of the source long-time dispersion clause

When n=0 is admitted, the singleton {0} is bounded and has Lebesgue volume
one, while every Gaussian heat law assigns it probability one. Thus the
unqualified long-time mass-to-zero clause cannot cover this dimension.
This file does not alter the frozen source or silently add n>0 to it.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

theorem sourceHeatLaw_zeroDimension_boundary :
    ∃ I : Set (EuclideanSpace ℝ (Fin 0)), MeasurableSet I ∧ Bornology.IsBounded I ∧
      volume I = 1 ∧
      (∀ t : ℝ≥0, sourceHeatLaw 0 t I = 1) ∧
      ¬ Tendsto (fun t : ℝ≥0 => (sourceHeatLaw 0 t I).toReal) atTop (𝓝 0) := by
  have he : ({0} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  refine ⟨{0}, measurableSet_singleton 0, Bornology.isBounded_singleton, ?_, ?_, ?_⟩
  · rw [volume_euclideanSpace_eq_dirac]
    simp
  · intro t
    rw [he, measure_univ]
  · intro ht
    have hh : Tendsto (fun _ : ℝ≥0 => (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [he, measure_univ, ENNReal.toReal_one] using ht
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hh
    norm_num at h01

end ProSto.Gaussian
