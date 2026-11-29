import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Evaluating an integrated multilinear derivative

Source: `ch-gaussiennes.tex:435–440`. This lemma records the pointwise
currying identity for the Bochner integral of a multilinear field. It does not
assert differentiability of a parametric integral; it is the finite-dimensional
evaluation bridge needed when iterating that argument.
-/

open MeasureTheory

namespace ProSto.Gaussian

noncomputable section

abbrev MaxwellMulti (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G

/-- Curry the first slot of an `(n+1)`-linear derivative into a continuous
linear map valued in the `n`-linear derivatives. -/
noncomputable def maxwellCurryLeft (E G : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :
    MaxwellMulti E G (n + 1) →L[ℝ] E →L[ℝ] MaxwellMulti E G n :=
  (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => E) G).toContinuousLinearEquiv.toContinuousLinearMap

variable {E G α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace α] {μ : Measure α}

/-- Evaluating the first slot of the curry of an integral is the integral of
the multilinear field evaluated on the full vector of arguments. -/
theorem maxwell_integral_curry_apply (n : ℕ)
    (f : α → MaxwellMulti E G (n + 1)) (hf : Integrable f μ)
    (x : E) (v : Fin n → E) :
    (maxwellCurryLeft E G n (∫ a, f a ∂μ)) x v =
      ∫ a, f a (Fin.cons x v) ∂μ := by
  simp [maxwellCurryLeft, continuousMultilinearCurryLeftEquiv_apply,
    ContinuousMultilinearMap.integral_apply hf]

end

end ProSto.Gaussian
