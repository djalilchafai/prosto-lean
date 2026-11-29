import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Basic

/-! The lower bidiagonal map from the observations to the innovations of
the scalar AR(1) example in `ch-gaussiennes.tex`, lines 864–871. -/

open MeasureTheory
open scoped Matrix

namespace ProSto.Gaussian

/-- The first subdiagonal entry is present precisely when j+1=i as natural
numbers. In particular the top-left entry has no predecessor contribution. -/
def gaussianARInnovationMatrix (θ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => (if j = i then 1 else 0) - (if j.val + 1 = i.val then θ else 0)

/-- The printed transform is lower triangular with determinant one. -/
theorem gaussianARInnovationMatrix_triangular_det (θ : ℝ) (n : ℕ) :
    (gaussianARInnovationMatrix θ n).IsLowerTriangular ∧
      (gaussianARInnovationMatrix θ n).det = 1 := by
  have ht : (gaussianARInnovationMatrix θ n).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [gaussianARInnovationMatrix, show j ≠ i by intro h; subst j; omega,
      show j.val + 1 ≠ i.val by omega]
  refine ⟨ht, ?_⟩
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [gaussianARInnovationMatrix]

/-- Multiplication by the bidiagonal matrix recovers the complete innovation
prefix from the recursion and its initial observation X₀ = ε₀. -/
theorem gaussianAR_innovations_eq_matrix_mulVec
    (θ : ℝ) (X ε : ℕ → ℝ) (h0 : X 0 = ε 0) (hstep : ∀ k, X (k + 1) = θ * X k + ε (k + 1))
    (n : ℕ) :
    (fun i : Fin (n + 1) => ε i.val) =
      gaussianARInnovationMatrix θ n *ᵥ (fun j => X j.val) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [gaussianARInnovationMatrix, Matrix.mulVec, dotProduct, ite_mul] using h0.symm
  · have hprev (j : Fin (n + 1)) : j.val + 1 = k.val + 1 ↔ j = k.castSucc := by
      simp [Fin.ext_iff]
    simp only [Matrix.mulVec, dotProduct, gaussianARInnovationMatrix, sub_mul, ite_mul,
      one_mul, zero_mul, hprev, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Fin.val_succ, Fin.val_castSucc]
    linarith [hstep k.val]

/-- On an original probability space the same formula holds simultaneously
at every prefix length for an almost-sure recursion. -/
theorem gaussianAR_innovations_eq_matrix_mulVec_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ : ℝ) (X ε : ℕ → Ω → ℝ)
    (h0 : X 0 =ᵐ[P] ε 0) (hstep : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω) :
    ∀ᵐ ω ∂P, ∀ n, (fun i : Fin (n + 1) => ε i.val ω) =
      gaussianARInnovationMatrix θ n *ᵥ (fun j => X j.val ω) := by
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω₀ hω
  exact gaussianAR_innovations_eq_matrix_mulVec θ (fun k => X k ω) (fun k => ε k ω) hω₀ hω

end ProSto.Gaussian
