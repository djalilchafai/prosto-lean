import ProSto.Gaussian.CochranChiSquareCoordinateSum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The diagonal projection has a chi-square squared-norm law

Source: `ch-gaussiennes.tex:338–342`. For the diagonal matrix with `d` ones
and a complementary zero block, the squared norm keeps exactly the first
`d` independent standard-normal coordinates. This file splits the product
Gaussian over `Fin d ⊕ Fin q`, discards the probability-one complementary
block, and identifies the remaining sum of squares with `chiSquareLaw d`.
The zero-dimensional case is included by the same finite-product argument.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The squared norm after the diagonal projection `diag(1^d, 0^q)` on
`EuclideanSpace ℝ (Fin d ⊕ Fin q)`: only the first coordinate block remains. -/
def cochranDiagonalProjectionSquaredNorm {d q : ℕ}
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin q)) : ℝ :=
  ∑ i : Fin d, (z (Sum.inl i)) ^ 2

/-- The corresponding diagonal linear projection, written in coordinates. -/
def cochranDiagonalProjection {d q : ℕ}
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin q)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin q) :=
  WithLp.toLp 2 (fun i : Fin d ⊕ Fin q =>
    match i with
    | Sum.inl k => z (Sum.inl k)
    | Sum.inr _ => 0)

/-- Its squared norm is the sum of the squares of the retained coordinates. -/
theorem norm_sq_cochranDiagonalProjection {d q : ℕ}
    (z : EuclideanSpace ℝ (Fin d ⊕ Fin q)) :
    ‖cochranDiagonalProjection z‖ ^ 2 = cochranDiagonalProjectionSquaredNorm z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [cochranDiagonalProjection, cochranDiagonalProjectionSquaredNorm,
    Fintype.sum_sum_type]

/-- The product Gaussian on `Fin d ⊕ Fin q`, after the diagonal projection,
has squared-norm law `chiSquareLaw d`. -/
theorem cochran_diagonalProjectionSumIndex_squaredNorm_law
    (d q : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin q))).map
      (cochranDiagonalProjectionSquaredNorm (d := d) (q := q)) = chiSquareLaw d := by
  let μ : (i : Fin d ⊕ Fin q) → Measure ℝ := fun _ => gaussianReal 0 1
  let split : (∀ i : Fin d ⊕ Fin q, ℝ) ≃ᵐ
      ((Fin d → ℝ) × (Fin q → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin q => ℝ)
  let sumSquares : (Fin d → ℝ) → ℝ := fun x => ∑ i, x i ^ 2
  have hSplit : (Measure.pi μ).map split =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin q => gaussianReal 0 1)) := by
    exact (measurePreserving_sumPiEquivProdPi μ).map_eq
  have hMeasDiagonal : Measurable
      (cochranDiagonalProjectionSquaredNorm (d := d) (q := q)) := by
    unfold cochranDiagonalProjectionSquaredNorm
    fun_prop
  rw [← map_pi_eq_stdGaussian]
  have hNorm (z : ∀ i : Fin d ⊕ Fin q, ℝ) :
      cochranDiagonalProjectionSquaredNorm (d := d) (q := q) (WithLp.toLp 2 z) =
        sumSquares (fun i => z (Sum.inl i)) := by
    simp [cochranDiagonalProjectionSquaredNorm, sumSquares]
  have hComp :
      (fun z : ∀ i : Fin d ⊕ Fin q, ℝ =>
        cochranDiagonalProjectionSquaredNorm (d := d) (q := q) (WithLp.toLp 2 z)) =
      sumSquares ∘ Prod.fst ∘ split := by
    funext z
    rw [hNorm]
    rfl
  rw [Measure.map_map hMeasDiagonal (by fun_prop)]
  change (Measure.pi μ).map
    (fun z => cochranDiagonalProjectionSquaredNorm (d := d) (q := q)
      (WithLp.toLp 2 z)) = _
  rw [hComp]
  change (Measure.pi μ).map ((sumSquares ∘ Prod.fst) ∘ split) = _
  rw [← Measure.map_map (by fun_prop) split.measurable, hSplit]
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_fst_prod]
  simp [sumSquares, chiSquareLaw_eq_product_sum_squares]

/-- The diagonal matrix with `d` initial ones and `q` zeroes has the source
chi-square squared-norm law. The `Fin d ⊕ Fin q` indexing is the source's
`Fin (d+q)` order transported by `finSumFinEquiv`. -/
theorem cochran_diagonalProjection_squaredNorm_law
    (d q : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin q))).map
      (fun z => ‖cochranDiagonalProjection z‖ ^ 2) = chiSquareLaw d := by
  rw [show (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin q) =>
      ‖cochranDiagonalProjection z‖ ^ 2) =
      cochranDiagonalProjectionSquaredNorm (d := d) (q := q) by
        funext z
        exact norm_sq_cochranDiagonalProjection z]
  exact cochran_diagonalProjectionSumIndex_squaredNorm_law d q

/-- The same law on the usual `Fin (d+q)` coordinate order. This formulation
uses the canonical reindexing which sends the first `d` coordinates to the
left summand and the remaining `q` coordinates to the right summand. -/
theorem cochran_diagonalFinPrefixProjection_squaredNorm_law
    (d q : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (d + q)))).map
      (fun z => ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        finSumFinEquiv.symm).symm
          (cochranDiagonalProjection
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              finSumFinEquiv.symm) z))‖ ^ 2) = chiSquareLaw d := by
  let e : EuclideanSpace ℝ (Fin (d + q)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d ⊕ Fin q) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm
  have hStd :
      (stdGaussian (EuclideanSpace ℝ (Fin (d + q)))).map e =
        stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin q)) :=
    stdGaussian_map e
  have hSquaredMeas : Measurable
      (fun z => ‖cochranDiagonalProjection (d := d) (q := q) z‖ ^ 2) := by
    have hEq : (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin q) =>
        ‖cochranDiagonalProjection (d := d) (q := q) z‖ ^ 2) =
        cochranDiagonalProjectionSquaredNorm (d := d) (q := q) := by
      funext z
      exact norm_sq_cochranDiagonalProjection z
    rw [hEq]
    unfold cochranDiagonalProjectionSquaredNorm
    fun_prop
  have hFun :
      (fun z : EuclideanSpace ℝ (Fin (d + q)) =>
        ‖e.symm (cochranDiagonalProjection (d := d) (q := q) (e z))‖ ^ 2) =
      (fun z => ‖cochranDiagonalProjection (d := d) (q := q) z‖ ^ 2) ∘ e := by
    funext z
    simp [e]
  rw [hFun, ← Measure.map_map hSquaredMeas (by fun_prop), hStd]
  exact cochran_diagonalProjection_squaredNorm_law d q

end ProSto.Gaussian
