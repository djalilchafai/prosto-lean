import ProSto.Basics.StableLevyCadlagCylindricalSpace
import Mathlib.MeasureTheory.Constructions.Projective

/-! Actual laws on the cylindrical càdlàg space are determined by their
finite dense-time observation laws. No completion of the probability
space or identity of raw filtrations is assumed. This does not identify
the cylindrical sigma algebra with a Skorokhod Borel sigma algebra. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagPath_measure_ext (μ ν : Measure StableLevyCadlagPath)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ℕ,
      μ.map (fun x => I.restrict (stableLevyCadlagDenseObservation x)) =
      ν.map (fun x => I.restrict (stableLevyCadlagDenseObservation x))) : μ = ν := by
  let P : (I : Finset ℕ) → Measure (I → ℝ) :=
    fun I => μ.map (fun x => I.restrict (stableLevyCadlagDenseObservation x))
  have hI (I : Finset ℕ) : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hμ : IsProjectiveLimit (μ.map stableLevyCadlagDenseObservation) P := by
    intro I
    rw [Measure.map_map (hI I) stableLevyCadlagDenseObservation_measurable]
    rfl
  have hν : IsProjectiveLimit (ν.map stableLevyCadlagDenseObservation) P := by
    intro I
    rw [Measure.map_map (hI I) stableLevyCadlagDenseObservation_measurable]
    exact (h I).symm
  let (I : Finset ℕ) : IsProbabilityMeasure (P I) := by unfold P;infer_instance
  have he : μ.map stableLevyCadlagDenseObservation = ν.map stableLevyCadlagDenseObservation := hμ.unique hν
  apply Measure.ext
  intro s hs
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [← Measure.map_apply stableLevyCadlagDenseObservation_measurable hS,
    ← Measure.map_apply stableLevyCadlagDenseObservation_measurable hS,he]

end ProSto.Basics
