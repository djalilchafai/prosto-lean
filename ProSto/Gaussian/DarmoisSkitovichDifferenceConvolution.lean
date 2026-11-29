import ProSto.Gaussian.DarmoisSkitovichIteratedDifference
import Mathlib.Analysis.Convolution

/-! Actual convolution commutes with finite differences. Compact support and
continuity supply the required integrability; no integrable-derivative or
moment assumption is added to a probability characterization. -/
open MeasureTheory ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichDifference_continuous (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) :
    Continuous (darmoisSkitovichDifference h f) :=
  (hf.comp (continuous_id.add continuous_const)).sub hf

theorem darmoisSkitovichIteratedDifference_continuous (f : ℝ → ℝ)
    (hf : Continuous f) (hs : List ℝ) :
    Continuous (darmoisSkitovichIteratedDifference hs f) := by
  induction hs with
  | nil => exact hf
  | cons h hs ih => exact darmoisSkitovichDifference_continuous _ ih h

theorem darmoisSkitovichDifference_convolution (φ f : ℝ → ℝ)
    (hφ : HasCompactSupport φ) (hcφ : Continuous φ) (hf : Continuous f) (h : ℝ) :
    darmoisSkitovichDifference h (φ ⋆ f) = φ ⋆ (darmoisSkitovichDifference h f) := by
  funext x
  have hi₁ := hφ.convolutionExists_left (μ := (volume : Measure ℝ)) (lsmul ℝ ℝ) hcφ hf.locallyIntegrable (x+h)
  have hi₂ := hφ.convolutionExists_left (μ := (volume : Measure ℝ)) (lsmul ℝ ℝ) hcφ hf.locallyIntegrable x
  change (∫ t : ℝ, φ t * f (x+h-t)) - (∫ t : ℝ, φ t * f (x-t)) =
    ∫ t : ℝ, φ t * (f (x-t+h)-f (x-t))
  change Integrable (fun t : ℝ => φ t * f (x+h-t)) volume at hi₁
  change Integrable (fun t : ℝ => φ t * f (x-t)) volume at hi₂
  rw [← integral_sub hi₁ hi₂]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [show x-t+h=x+h-t by ring]
  ring

theorem darmoisSkitovichIteratedDifference_convolution (φ f : ℝ → ℝ)
    (hφ : HasCompactSupport φ) (hcφ : Continuous φ) (hf : Continuous f) (hs : List ℝ) :
    darmoisSkitovichIteratedDifference hs (φ ⋆ f) =
      φ ⋆ (darmoisSkitovichIteratedDifference hs f) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rw [darmoisSkitovichIteratedDifference_cons, ih,
        darmoisSkitovichDifference_convolution φ _ hφ hcφ
          (darmoisSkitovichIteratedDifference_continuous f hf hs)]
      rfl

end ProSto.Gaussian
