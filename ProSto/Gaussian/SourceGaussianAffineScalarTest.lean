import ProSto.Gaussian.VgcovFiniteDimensionalParameters

/-! The scalar projection proof for a rectangular affine transformation in
`ch-gaussiennes.tex`, lines 203–204. -/

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped ProbabilityTheory

namespace ProSto.Gaussian

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}

/-- A test of the output vector is the translation by the test of the shift
of the input test at the transposed matrix. -/
theorem affine_scalar_test_transpose (A : Matrix κ ι ℝ) (b t : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ t (b + matrixEuclideanMap A x) =
      inner ℝ t b + inner ℝ (WithLp.toLp 2 (A.transpose.mulVec t.ofLp)) x := by
  rw [inner_add_right, ← matrixEuclideanMap_adjoint_apply, ContinuousLinearMap.adjoint_inner_left]

/-- The actual scalar projection on the original space has the translated
Gaussian law of the input projection, including when its variance vanishes. -/
theorem gaussian_affine_scalar_test_law (hX : HasGaussianLaw X P)
    (A : Matrix κ ι ℝ) (b t : EuclideanSpace ℝ κ) :
    let Z := fun ω => inner ℝ (WithLp.toLp 2 (A.transpose.mulVec t.ofLp)) (X ω)
    HasLaw (fun ω => inner ℝ t (b + matrixEuclideanMap A (X ω)))
      (gaussianReal (P[Z] + inner ℝ t b) (Var[Z; P]).toNNReal) P := by
  let u := WithLp.toLp 2 (A.transpose.mulVec t.ofLp)
  let Z := fun ω => inner ℝ u (X ω)
  have hZ : HasGaussianLaw Z P := hX.map_fun (toDual ℝ _ u)
  have ht : Measurable (fun z : ℝ => inner ℝ t b + z) := by fun_prop
  simp_rw [affine_scalar_test_transpose]
  refine ⟨ht.comp_aemeasurable hZ.aemeasurable, ?_⟩
  calc
    P.map (fun ω => inner ℝ t b + Z ω) = (P.map Z).map (inner ℝ t b + ·) :=
      (AEMeasurable.map_map_of_aemeasurable ht.aemeasurable hZ.aemeasurable).symm
    _ = _ := by rw [hZ.map_eq_gaussianReal, gaussianReal_map_const_add]

/-- The same transpose gives the affine characteristic-function formula.
Only almost-everywhere measurability of the input vector is needed. -/
theorem affine_charFun_transpose (hX : AEMeasurable X P) (A : Matrix κ ι ℝ)
    (b t : EuclideanSpace ℝ κ) :
    charFun (P.map (fun ω => b + matrixEuclideanMap A (X ω))) t =
      Complex.exp (inner ℝ t b * Complex.I) *
        charFun (P.map X) (WithLp.toLp 2 (A.transpose.mulVec t.ofLp)) := by
  let L := matrixEuclideanMap A
  have hAX := L.continuous.measurable.comp_aemeasurable hX
  have ht : Measurable (fun z : EuclideanSpace ℝ κ => b + z) := by fun_prop
  change charFun (P.map ((b + ·) ∘ (⇑L ∘ X))) t = _
  rw [← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable hAX,
    charFun_map_const_add, real_inner_comm b t, mul_comm]
  congr 1
  rw [← AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX,
    charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop), charFun_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [← ContinuousLinearMap.adjoint_inner_right, matrixEuclideanMap_adjoint_apply]

end ProSto.Gaussian
