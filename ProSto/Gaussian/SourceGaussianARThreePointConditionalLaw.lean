import ProSto.Gaussian.GaussianSimulationSourceLaw
import ProSto.Gaussian.ConditionalIndependenceSource

/-! The explicit conditional product law of (X₀,X₂) given X₁ in the
AR(1) example in `ch-gaussiennes.tex`, lines 876–880. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section
namespace ProSto.Gaussian

/-- The two neighboring observations are conditionally independent. The
first conditional variance is 1/(1+θ²), while the second is one. -/
theorem gaussianAR_three_point_conditional_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω) :
    condDistrib (fun ω => (X 0 ω, X 2 ω)) (X 1) P =ᵐ[P.map (X 1)]
      fun x => (gaussianReal (θ * x / (1 + θ ^ 2)) (1 / (1 + θ ^ 2) : ℝ).toNNReal).prod
        (gaussianReal (θ * x) 1) := by
  let a := θ / (1 + θ ^ 2)
  let b := 1 / (1 + θ ^ 2)
  let W (ω : Ω) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![X 1 ω, X 0 ω - a * X 1 ω, X 2 ω - θ * X 1 ω]
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![θ,1,0], ![1-a*θ,-a,0], ![0,0,1]]
  let d : Fin 3 → ℝ := ![1 + θ ^ 2, b, 1]
  have hpos : 0 < 1 + θ ^ 2 := by positivity
  have hcov : A * A.transpose = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [A, d, a, b, Matrix.diagonal_apply,
        Fin.sum_univ_succ] <;> field_simp [hpos.ne'] <;> ring
  have hpdf : (Matrix.diagonal d).PosSemidef := by
    rw [← hcov]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  have hW : HasLaw W (multivariateGaussian 0 (Matrix.diagonal d)) P := by
    rw [← hcov]
    apply (gaussianSimulationDraw_hasLaw P (fun i : Fin 3 => ε i.val)
      (hi.precomp Fin.val_injective) (fun i => hε i.val) 0 A).congr
    filter_upwards [h0, hs 0, hs 1] with ω he0 he1 he2
    change X 1 ω = θ * X 0 ω + ε 1 ω at he1
    change X 2 ω = θ * X 1 ω + ε 2 ω at he2
    ext i
    rw [gaussianSimulationDraw_coordinate]
    fin_cases i <;> simp [W, A, Fin.sum_univ_succ, he2, he1, he0]
    ring
  have hI := (vgcov_source_coordinate_equivalences W 0 _ hpdf hW).2.2.mpr
    (Matrix.isDiag_diagonal d)
  have hm (i : Fin 3) : Measurable (fun ω => W ω i) := by
    fin_cases i <;> dsimp [W] <;> fun_prop
  have hL (i : Fin 3) : HasLaw (fun ω => W ω i) (gaussianReal 0 (d i).toNNReal) P := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hpdf (i := i)).fun_comp_hasLaw hW
  let R := fun ω => (W ω 1, W ω 2)
  have hR : HasLaw R ((gaussianReal 0 b.toNNReal).prod (gaussianReal 0 1)) P := by
    simpa [R, d] using (hI.indepFun (show (1 : Fin 3) ≠ 2 by decide)).hasLaw_prod (hL 1) (hL 2)
  have hind : IndepFun (X 1) R P :=
    (hI.indepFun_prodMk hm 1 2 0 (by decide) (by decide)).symm
  let pred := fun x : ℝ => (a * x, θ * x)
  have hp : Measurable pred := by fun_prop
  have h := condDistrib_eq_shiftKernel_of_independent_residual (X 1) R
    (fun ω => (X 0 ω, X 2 ω)) (hXm 1) ((hm 1).prodMk (hm 2)) ((hXm 0).prodMk (hXm 2))
    pred hp hind (fun ω => by apply Prod.ext <;> dsimp [pred, R, W] <;> ring)
  filter_upwards [h] with x hx
  rw [hx, regressionShiftKernel_apply, hR.map_eq]
  change ((gaussianReal 0 b.toNNReal).prod (gaussianReal 0 1)).map
    (Prod.map (a * x + ·) (θ * x + ·)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_add,
    gaussianReal_map_const_add, zero_add, zero_add]
  rw [show a * x = θ * x / (1 + θ ^ 2) by dsimp [a]; ring]

end ProSto.Gaussian
