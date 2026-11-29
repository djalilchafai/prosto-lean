import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Positivity of `-Δ` by integration by parts

Source: `ch-martingales.tex`, lines 140–144:
“Certains préfèrent les opérateurs positifs et l'intégration par parties
`∫(-Δf) f dx = ∫|∇f|² dx ≥ 0`, qui fait que `-Δ` est un opérateur positif, ce qui
rend naturel de dire que `f` est surharmonique si `-Δf ≥ 0`.”

The source gives no domain or boundary condition; we take the standard
setting where the boundary terms vanish: `f : E → ℝ` of class `C²` with compact
support on a finite-dimensional real inner product space `E` (e.g. `ℝ^d`),
integrated against any additive Haar measure (e.g. Lebesgue measure). `Δ` is
Mathlib's Laplacian and `|∇f(x)| = ‖Df(x)‖` (the norm of the differential,
equal to the Euclidean norm of the gradient). All integrands are integrable,
so the identity is an identity of genuine Lebesgue integrals.
-/

open MeasureTheory InnerProductSpace Laplacian
open scoped InnerProductSpace

namespace ProSto.Martingales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_sq_dual_eq_sum {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (L : StrongDual ℝ E) : ‖L‖ ^ 2 = ∑ i, (L (v i)) ^ 2 := by
  set w := (toDual ℝ E).symm L
  have hL : ‖L‖ = ‖w‖ := by simp [w]
  have hLv : ∀ i, L (v i) = ⟪w, v i⟫_ℝ := fun i => (toDual_symm_apply).symm
  rw [hL, ← real_inner_self_eq_norm_sq, ← v.sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hLv i, real_inner_comm (v i) w, sq]

/-- Lines 140–144: for `f` of class `C²` with compact support,
`∫ (-Δf) f = ∫ |∇f|² ≥ 0`, all integrands being integrable. -/
theorem source_integration_by_parts_positive_laplacian (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (fun x => -(Δ f) x * f x) μ ∧
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
    ∫ x, -(Δ f) x * f x ∂μ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ∧
    0 ≤ ∫ x, -(Δ f) x * f x ∂μ := by
  set v := stdOrthonormalBasis ℝ E
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hfdd : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable one_ne_zero
  have hcf : Continuous (fderiv ℝ f) := hf1.continuous
  have hcff : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  -- directional derivatives
  set g : _ → E → ℝ := fun i x => fderiv ℝ f x (v i) with hg
  have hgcont : ∀ i, Continuous (g i) := fun i => hcf.clm_apply continuous_const
  have hgcs : ∀ i, HasCompactSupport (g i) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L (v i)) (by simp)
  have hgd : ∀ i x, HasFDerivAt (g i) ((fderiv ℝ (fderiv ℝ f) x).flip (v i)) x := fun i x => by
    have h := (hfdd x).hasFDerivAt.clm_apply (hasFDerivAt_const (v i) x)
    simpa using h
  have hgderiv : ∀ i x, fderiv ℝ (g i) x (v i) = iteratedFDeriv ℝ 2 f x ![v i, v i] := by
    intro i x
    rw [(hgd i x).fderiv, iteratedFDeriv_two_apply]
    simp
  have hlap : ∀ x, (Δ f) x = ∑ i, fderiv ℝ (g i) x (v i) := fun x => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v]
    simp only [hgderiv]
  have hsecond : ∀ i, Continuous fun x => fderiv ℝ (g i) x (v i) := fun i => by
    have : (fun x => fderiv ℝ (g i) x (v i)) = fun x => fderiv ℝ (fderiv ℝ f) x (v i) (v i) := by
      funext x; rw [(hgd i x).fderiv]; rfl
    rw [this]; exact (hcff.clm_apply continuous_const).clm_apply continuous_const
  -- integration by parts in each direction
  have hibp : ∀ i, ∫ x, f x * fderiv ℝ (g i) x (v i) ∂μ = -∫ x, (g i x) ^ 2 ∂μ := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f) (g := g i)
      (v := v i)
      (((hgcont i).mul (hgcont i)).integrable_of_hasCompactSupport ((hgcs i).mul_left))
      ((hf.continuous.mul (hsecond i)).integrable_of_hasCompactSupport hc.mul_right)
      ((hf.continuous.mul (hgcont i)).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hfd x) (fun x _ => (hgd i x).differentiableAt)
    rw [h]; simp only [hg, sq]
  have hint_i : ∀ i, Integrable (fun x => f x * fderiv ℝ (g i) x (v i)) μ := fun i =>
    (hf.continuous.mul (hsecond i)).integrable_of_hasCompactSupport hc.mul_right
  have hsq_i : ∀ i, Integrable (fun x => (g i x) ^ 2) μ := fun i => by
    simp only [sq]
    exact ((hgcont i).mul (hgcont i)).integrable_of_hasCompactSupport (hgcs i).mul_left
  have hnorm : ∀ x, ‖fderiv ℝ f x‖ ^ 2 = ∑ i, (g i x) ^ 2 := fun x =>
    norm_sq_dual_eq_sum v (fderiv ℝ f x)
  have hlhs : (fun x => -(Δ f) x * f x) = fun x => -∑ i, f x * fderiv ℝ (g i) x (v i) := by
    funext x; rw [hlap x, neg_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hI1 : Integrable (fun x => -(Δ f) x * f x) μ := by
    rw [hlhs]; exact (integrable_finset_sum _ fun i _ => hint_i i).neg
  have hI2 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
    simp only [hnorm]; exact integrable_finset_sum _ fun i _ => hsq_i i
  have heq : ∫ x, -(Δ f) x * f x ∂μ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    rw [hlhs, integral_neg, integral_finset_sum _ fun i _ => hint_i i]
    simp only [hibp, hnorm]
    rw [integral_finset_sum _ fun i _ => hsq_i i, Finset.sum_neg_distrib, neg_neg]
  refine ⟨hI1, hI2, heq, ?_⟩
  rw [heq]; exact integral_nonneg fun x => sq_nonneg _

end ProSto.Martingales
