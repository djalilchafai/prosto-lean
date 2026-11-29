import ProSto.Martingales.DoobPositiveSourceIncreasingPart
import ProSto.Martingales.DoobPositiveSupermartingaleStoppedEnergyAE

/-!
# Source assembly of the stopped energy bound

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1750–1777.
This wrapper uses the exact canonical conditional-increment Doob decomposition
of `Y=f(X)`. Its a.s. monotonicity and `[0,1]` bounds feed the a.e. stopped
energy result; they are not strengthened to pointwise path assumptions. The
threshold and stopped martingale are constructed in the energy module.
-/

open MeasureTheory
open scoped ProbabilityTheory NNReal

namespace ProSto.Martingales

/-- For the source positive supermartingale, the canonical Doob decomposition
of `Y=f(X)` yields the finite-horizon stopped estimate at every nonnegative
threshold. This is the `T_R` energy step; the later limit in `R` and Fatou
remain separate.
-/
theorem doobPositiveSource_stoppedEnergy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
    let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
    ∀ (R : ℝ) (n : ℕ), 0 ≤ R →
      ∫ ω, (doobPositiveMartingaleStoppedAt M
        (doobPositiveDriftTruncationTime A R) n ω) ^ 2 ∂μ ≤ 1 := by
  dsimp
  let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
  have hTransform := doobPositiveTransform_of_positive_supermartingale
    ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := hTransform.1
  have hYrange : ∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1 := hTransform.2
  rcases hYsub with ⟨hYadapted, _, hYintegrable⟩
  have hYstrong : ∀ n, StronglyMeasurable[ℱ n] (Y n) := hYadapted
  obtain ⟨hA0, _, _, _, _, _, hApred, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYintegrable hYstrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
  have hAmonoAE : ∀ᵐ ω ∂μ, Monotone (fun k => A k ω) := by
    filter_upwards
      [doobPredictableCandidate_increasing_and_nonneg_ae ℱ Y hTransform.1]
      with ω hω
    simpa [A, doobExistencePredictablePart, doobPredictableCandidate] using hω.1
  have hA0' : ∀ ω, A 0 ω = 0 := by
    intro ω
    exact congrFun hA0 ω
  have hAadapted' : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)) := by
    intro k
    simpa [A, doobExistencePredictablePart] using hApred k
  have hYadapted' : ∀ k, StronglyMeasurable[ℱ k] (Y k) := hYadapted
  intro R n hR
  exact doobPositiveDriftStoppedSecondMoment_le_one_ae ℱ Y M A R n hR
    hMmart hAadapted' hDecomp hYadapted' hA0' hAmonoAE hYrange

end ProSto.Martingales
