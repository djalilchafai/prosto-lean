import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# From Maxwell law invariance to pointwise density invariance

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 406–412. Preservation of volume
by a linear isometry transports the density. Uniqueness gives equality almost
everywhere; continuity upgrades it to equality everywhere. This supplies the
source's passage from rotational invariance of the law to that of its density.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A continuous nonnegative density of an invariant law is pointwise invariant
under the same linear isometry. -/
theorem maxwell_continuous_density_invariant
    (μ : Measure E) (f : E → ℝ) (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hDensity : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (U : E ≃ₗᵢ[ℝ] E) (hInvariant : μ.map U = μ) :
    ∀ x, f (U x) = f x := by
  let p : E → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hp : Continuous p := ENNReal.continuous_ofReal.comp hf
  have hDensity' : μ = volume.withDensity p := hDensity
  have hMeasures : volume.withDensity (fun x => p (U x)) = volume.withDensity p := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    rw [U.measurePreserving.setLIntegral_comp_emb
      U.toHomeomorph.measurableEmbedding p s]
    have hSetMeas : MeasurableSet (U '' s) :=
      U.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
    have h := congrArg (fun ν : Measure E => ν (U '' s)) hInvariant
    rw [Measure.map_apply U.continuous.measurable hSetMeas,
      Set.preimage_image_eq _ U.injective] at h
    rw [hDensity', withDensity_apply _ hSetMeas, withDensity_apply _ hs] at h
    exact h.symm
  have hAE : (fun x => p (U x)) =ᵐ[volume] p :=
    (withDensity_eq_iff_of_sigmaFinite
      (hp.comp U.continuous).measurable.aemeasurable hp.measurable.aemeasurable).mp hMeasures
  have hPoint := (Continuous.ae_eq_iff_eq volume (hp.comp U.continuous) hp).mp hAE
  intro x
  have hVal := congrFun hPoint x
  exact (ENNReal.ofReal_eq_ofReal_iff (hf_nonneg _) (hf_nonneg _)).mp hVal

end ProSto.Gaussian
