import ProSto.Gaussian.GaussianVectorDefinition
import ProSto.Gaussian.VgcovFiniteDimensionalParameters

/-! Characteristic functions in the affine iid representation of a Gaussian
vector, as in `ch-gaussiennes.tex` lines 142–153. -/

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped RealInnerProductSpace MatrixOrder

namespace ProSto.Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The characteristic function of the affine image of independent standard
normals factors into the translation phase and the Gaussian at the transposed
test vector. This also evaluates the exponent using the Gram matrix. -/
theorem gaussian_affine_iid_charFun (m : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ)
    (t : EuclideanSpace ℝ ι) :
    let Z := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let law := Z.map (fun z => m + matrixEuclideanMap A (WithLp.toLp 2 z))
    let u := WithLp.toLp 2 (A.transpose *ᵥ t.ofLp)
    charFun law t = Complex.exp (inner ℝ t m * Complex.I) *
        charFun (stdGaussian (EuclideanSpace ℝ ι)) u ∧
      charFun law t = Complex.exp (inner ℝ t m * Complex.I -
        (t.ofLp ⬝ᵥ (A * A.transpose) *ᵥ t.ofLp : ℝ) / 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let L := matrixEuclideanMap A
  let u := WithLp.toLp 2 (A.transpose *ᵥ t.ofLp)
  have hmap : (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        (fun z => m + matrixEuclideanMap A (WithLp.toLp 2 z)) =
      (μ.map L).map (m + ·) := by
    rw [Measure.map_map (by fun_prop) L.continuous.measurable]
    rw [show μ = (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (WithLp.toLp 2) from
      map_pi_eq_stdGaussian.symm, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hlinear : charFun (μ.map L) t = charFun μ u := by
    rw [charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop),
      charFun_apply]
    apply integral_congr_ae
    filter_upwards with z
    rw [← ContinuousLinearMap.adjoint_inner_right, matrixEuclideanMap_adjoint_apply]
  have hs : ‖u‖ ^ 2 = t.ofLp ⬝ᵥ (A * A.transpose) *ᵥ t.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u, star_trivial]
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  dsimp only
  rw [hmap, charFun_map_const_add, hlinear, real_inner_comm m t, mul_comm]
  refine ⟨rfl, ?_⟩
  rw [show charFun μ u = Complex.exp (- ‖u‖ ^ 2 / 2) from charFun_stdGaussian u,
    ← Complex.exp_add]
  congr 1
  push_cast [← hs]
  ring

omit [DecidableEq ι] in
/-- With the mean and a chosen covariance factor from clause (ii), the
characteristic-function computation gives the law of the original vector on
the actual product space of independent standard normal coordinates. -/
theorem gaussian_affine_iid_eq_original_of_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ ι) (_hX : Measurable X)
    (m : EuclideanSpace ℝ ι) (K A : Matrix ι ι ℝ)
    (h : GaussianCharacteristicParameters (P.map X) m K) (hA : A * A.transpose = K) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        (fun z => m + matrixEuclideanMap A (WithLp.toLp 2 z)) = P.map X := by
  apply Measure.ext_of_charFun
  funext t
  rw [(gaussian_affine_iid_charFun m A t).2, hA, h.2 t]

/-- Clause (ii) supplies the factor and yields the source affine realization
together with the independence and scalar laws of its coordinates. -/
theorem gaussian_characteristic_exists_affine_iid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ ι) (hX : Measurable X)
    (m : EuclideanSpace ℝ ι) (K : Matrix ι ι ℝ)
    (h : GaussianCharacteristicParameters (P.map X) m K) :
    let Q := Measure.pi (fun _ : ι => gaussianReal 0 1)
    iIndepFun (fun i (z : ι → ℝ) => z i) Q ∧
      (∀ i, HasLaw (fun z : ι → ℝ => z i) (gaussianReal 0 1) Q) ∧
      ∃ A : Matrix ι ι ℝ, A * A.transpose = K ∧
        Q.map (fun z => m + matrixEuclideanMap A (WithLp.toLp 2 z)) = P.map X := by
  let A := CFC.sqrt K
  have hA : A * A.transpose = K := gaussianCharacteristic_squareRoot_factor h
  exact ⟨gaussianAffineIid_coordinates_independent, gaussianAffineIid_coordinate_law,
    A, hA, gaussian_affine_iid_eq_original_of_factor P X hX m K A h hA⟩

end ProSto.Gaussian
