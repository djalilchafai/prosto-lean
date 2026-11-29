import ProSto.Martingales.DoobPositiveTransformSourceContracts
import ProSto.Martingales.DoobDecompositionExistence

/-!
# Source-facing expectation bound for the Doob increasing part

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1732–1748.
Starting from the positive supermartingale and the source transform, this
module constructs the bounded submartingale and its finite Doob decomposition.
It then derives `E[A_n] = E[Y_n - Y_0] ≤ 1`. The later monotone-convergence
argument is not included here.
-/

open MeasureTheory
open scoped ProbabilityTheory NNReal

namespace ProSto.Martingales

/-- The source transform and the conditional-increment Doob decomposition
give the displayed expectation identity and bound for each finite `n`.
The positivity convention is the course's coordinatewise a.s. nonnegativity.
-/
theorem doobPositiveSource_decompositionExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    ∃ A M : ℕ → Ω → ℝ,
      (∀ n ω, Y n ω = Y 0 ω + M n ω + A n ω) ∧
      (∀ n, ∫ ω, A n ω ∂μ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ) ∧
      (∀ n, ∫ ω, A n ω ∂μ ≤ 1) := by
  let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
  have hTransform := doobPositiveTransform_of_positive_supermartingale
    ℱ X hX hXpositive f hStrict hConvex
  have hYsub : Submartingale Y ℱ μ := hTransform.1
  have hYrange : ∀ n, 0 ≤ᵐ[μ] Y n ∧ Y n ≤ᵐ[μ] 1 := hTransform.2
  rcases hYsub with ⟨hYadapted, _, hYintegrable⟩
  have hYstrong : ∀ n, StronglyMeasurable[ℱ n] (Y n) := hYadapted
  obtain ⟨hA0, hM0, hAint, hAadapted, hMint, _, _, hMmart, hDecomp⟩ :=
    doobDecomposition_exists_from_conditional_increments ℱ Y hYintegrable hYstrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Y
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Y
  have hMexpect (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    have hCE := hMmart.condExp_ae_eq (show 0 ≤ n by omega)
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hCE
      _ = 0 := by
        have hM0fun : M 0 = fun _ : Ω => (0 : ℝ) := hM0
        rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => congrFun hM0fun ω)]
        simp
  have hYupper (n : ℕ) : ∫ ω, Y n ω ∂μ ≤ 1 := by
    have hYint : Integrable (Y n) μ := hYintegrable n
    calc
      ∫ ω, Y n ω ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ :=
        integral_mono_ae hYint (integrable_const 1) (hYrange n).2
      _ = 1 := by simp
  have hY0nonneg : 0 ≤ ∫ ω, Y 0 ω ∂μ :=
    integral_nonneg_of_ae (hYrange 0).1
  have hIdentity (n : ℕ) :
      ∫ ω, A n ω ∂μ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
    have hPointwise : A n = fun ω => Y n ω - Y 0 ω - M n ω := by
      funext ω
      have := hDecomp n ω
      linarith
    calc
      ∫ ω, A n ω ∂μ = ∫ ω, Y n ω - Y 0 ω - M n ω ∂μ :=
        integral_congr_ae
          (Filter.Eventually.of_forall fun ω => congrFun hPointwise ω)
      _ = (∫ ω, Y n ω - Y 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
        integral_sub ((hYintegrable n).sub (hYintegrable 0)) (hMint n)
      _ = ∫ ω, Y n ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
        rw [integral_sub (hYintegrable n) (hYintegrable 0), hMexpect n]
        ring
  refine ⟨A, M, ?_, hIdentity, ?_⟩
  · intro n ω
    exact hDecomp n ω
  · intro n
    rw [hIdentity n]
    linarith [hYupper n, hY0nonneg]

end ProSto.Martingales
