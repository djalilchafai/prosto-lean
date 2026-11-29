import ProSto.Brownian.PreBrownianUnitInterval
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! English D21. With the constant function first in the Hilbert basis, the
one-term partial sums for the two successive half intervals have covariance 1/4.
The limiting isonormal variables have the orthogonality criterion for independence. -/

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert)

omit [IsProbabilityMeasure P] in
include e in
/-- Starting from any of the bases admitted in the source, reflection gives a
basis with constant first element. The actual first partial sums of the two
increment series coincide and have nonzero covariance on the given space. -/
theorem english_hilbert_increment_partial_counterexample :
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let f := preBrownianUnitIndicator t - preBrownianUnitIndicator 0
    let g := preBrownianUnitIndicator 1 - preBrownianUnitIndicator t
    inner ℝ f g = 0 ∧
      ∃ b : HilbertBasis ℕ ℝ SourcePreBrownianHilbert,
        b 0 = preBrownianUnitIndicator 1 ∧
        let A := preBrownianHilbertPartial P X hX b f 1
        let B := preBrownianHilbertPartial P X hX b g 1
        (A : Ω → ℝ) =ᵐ[P] (fun ω => (1 / 2 : ℝ) * X 0 ω) ∧
        (B : Ω → ℝ) =ᵐ[P] (fun ω => (1 / 2 : ℝ) * X 0 ω) ∧
        covariance (A : Ω → ℝ) (B : Ω → ℝ) P = 1 / 4 ∧
        ¬ IndepFun (A : Ω → ℝ) (B : Ω → ℝ) P := by
  dsimp only
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let u := preBrownianUnitIndicator 1
  let f := preBrownianUnitIndicator t - preBrownianUnitIndicator 0
  let g := u - preBrownianUnitIndicator t
  have hnorm : ‖u‖ = 1 := by
    have h := preBrownianUnitIndicator_inner 1 1
    rw [real_inner_self_eq_norm_sq] at h
    change ‖u‖ ^ 2 = min (1 : ℝ) 1 at h
    rw [min_self] at h
    nlinarith [norm_nonneg u]
  let R := (ℝ ∙ (e 0 - u))ᗮ.reflection
  let b : HilbertBasis ℕ ℝ SourcePreBrownianHilbert := ⟨R.symm.trans e.repr⟩
  have hb : b 0 = u := by
    change R (e 0) = u
    exact Submodule.reflection_sub ((e.orthonormal.norm_eq_one 0).trans hnorm.symm)
  have hfg : inner ℝ f g = 0 := by
    simp only [f, g, u, inner_sub_left, inner_sub_right, preBrownianUnitIndicator_inner]
    norm_num [t, min_def]
  have hfu : inner ℝ f u = 1 / 2 := by
    norm_num [f, u, t, inner_sub_left, preBrownianUnitIndicator_inner, min_def]
  have hgu : inner ℝ g u = 1 / 2 := by
    simp only [g, u, inner_sub_left, preBrownianUnitIndicator_inner]
    norm_num [t, min_def]
  have hpart (v : SourcePreBrownianHilbert) (hv : inner ℝ v u = 1 / 2) :
      (preBrownianHilbertPartial P X hX b v 1 : Ω → ℝ) =ᵐ[P]
        (fun ω => (1 / 2 : ℝ) * X 0 ω) := by
    simp only [preBrownianHilbertPartial, Finset.range_one, Finset.sum_singleton, hb, hv]
    exact (Lp.coeFn_smul _ _).trans
      ((preBrownianNormalLp_ae P X hX 0).fun_comp (fun r => (1 / 2 : ℝ) * r))
  let Z := fun ω => (1 / 2 : ℝ) * X 0 ω
  have hc : covariance (preBrownianHilbertPartial P X hX b f 1)
      (preBrownianHilbertPartial P X hX b g 1) P = covariance Z Z P := by
    simp only [covariance, integral_congr_ae (hpart f hfu), integral_congr_ae (hpart g hgu)]
    apply integral_congr_ae
    filter_upwards [hpart f hfu, hpart g hgu] with ω hf hg
    rw [hf, hg]
  dsimp only [Z] at hc
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (hX 0).aemeasurable,
    (hX 0).variance_eq, variance_id_gaussianReal] at hc
  norm_num at hc
  refine ⟨hfg, b, hb, hpart f hfu, hpart g hgu, hc, fun hi => ?_⟩
  have hz := hi.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  linarith

/-- The limiting variables satisfy the Gaussian orthogonality criterion for
every source Hilbert basis and every pair of input functions. -/
theorem english_hilbert_limit_indep_iff_orthogonal (hind : iIndepFun X P)
    (f g : SourcePreBrownianHilbert) :
    IndepFun (preBrownianHilbertVariable P X hX e hind f)
      (preBrownianHilbertVariable P X hX e hind g) P ↔ inner ℝ f g = 0 := by
  let V := preBrownianHilbertVariable P X hX e hind
  have hc := preBrownianHilbertVariable_covariance P X hX e hind f g
  constructor
  · intro hi
    exact hc.symm.trans (hi.covariance_eq_zero (Lp.memLp _) (Lp.memLp _))
  · intro horth
    let v : Fin 2 → SourcePreBrownianHilbert := ![f, g]
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    have hj : HasGaussianLaw (fun ω => (V f ω, V g ω)) P :=
      (preBrownianHilbertVariable_finite_gaussian P X hX e hind v).map L
    exact hj.indepFun_of_covariance_eq_zero (hc.trans horth)

end ProSto.Brownian
