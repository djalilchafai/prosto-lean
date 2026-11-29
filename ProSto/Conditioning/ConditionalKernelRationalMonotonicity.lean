import ProSto.Conditioning.ConditionalKernelRadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Monotonicity of rational conditional distribution densities

Source: `ch-conditionnement.tex`, proof of `loicond`, the first property in
the simultaneous-version paragraph (around lines 1047–1055). For `r < s`,
the half-line submeasures satisfy `νᵣ ≤ νₛ`; their Radon–Nikodym densities
therefore satisfy `fᵣ ≤ fₛ` almost everywhere with respect to the first
marginal. This file proves that one rational-pair step, before the separate
countable simultaneous-version argument.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- Increasing the rational threshold enlarges the half-line submeasure. -/
theorem jointRationalHalfLineSubmeasure_mono
    (ρ : Measure (F × ℝ)) {r s : ℚ} (hrs : r ≤ s) :
    jointRationalHalfLineSubmeasure ρ r ≤ jointRationalHalfLineSubmeasure ρ s := by
  unfold jointRationalHalfLineSubmeasure
  refine Measure.map_mono ?_ measurable_fst
  apply Measure.restrict_mono
  · intro p hp
    change p.2 ≤ (r : ℝ) at hp
    exact le_trans hp (by exact_mod_cast hrs)
  · exact le_rfl

/-- For rational thresholds `r ≤ s`, the clipped Radon–Nikodym densities of
the corresponding half-line submeasures are ordered almost everywhere.

The proof uses the source's measure domination, the integral representation
of each density from `exists_jointRationalHalfLineDensity`, and Mathlib's
uniqueness/order criterion for nonnegative densities on a sigma-finite
measure. -/
theorem jointRationalHalfLineDensity_mono_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] {r s : ℚ} (hrs : r ≤ s) :
    jointRationalHalfLineDensity ρ r ≤ᵐ[jointFirstMarginal ρ]
      jointRationalHalfLineDensity ρ s := by
  let ν : Measure F := jointFirstMarginal ρ
  let νr : Measure F := jointRationalHalfLineSubmeasure ρ r
  let νs : Measure F := jointRationalHalfLineSubmeasure ρ s
  have hνr_le_νs : νr ≤ νs := jointRationalHalfLineSubmeasure_mono ρ hrs
  letI : IsFiniteMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  have hνr_density := exists_jointRationalHalfLineDensity ρ r
  have hνs_density := exists_jointRationalHalfLineDensity ρ s
  have hνr_meas : Measurable (jointRationalHalfLineDensity ρ r) := hνr_density.1
  have hνs_meas : Measurable (jointRationalHalfLineDensity ρ s) := hνs_density.1
  have hSetIntegral (B : Set F) (hB : MeasurableSet B) :
      (∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν) ≤
        ∫⁻ y in B, jointRationalHalfLineDensity ρ s y ∂ν := by
    calc
      (∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν) = νr B := by
        calc
          (∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν) =
              ρ (B ×ˢ Set.Iic (r : ℝ)) := (hνr_density.2.2 B hB).symm
          _ = νr B := (jointRationalHalfLineSubmeasure_apply ρ r hB).symm
      _ ≤ νs B := hνr_le_νs B
      _ = ∫⁻ y in B, jointRationalHalfLineDensity ρ s y ∂ν := by
        calc
          νs B = ρ (B ×ˢ Set.Iic (s : ℝ)) := jointRationalHalfLineSubmeasure_apply ρ s hB
          _ = ∫⁻ y in B, jointRationalHalfLineDensity ρ s y ∂ν := hνs_density.2.2 B hB
  change jointRationalHalfLineDensity ρ r ≤ᵐ[ν]
    jointRationalHalfLineDensity ρ s
  exact ae_le_of_forall_setLIntegral_le_of_sigmaFinite hνr_meas fun B hB hBfinite =>
    hSetIntegral B hB

end ProSto.Conditioning
