import ProSto.Gaussian.CochranSquareNormalDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The measure change of variables for the square of a standard normal

Source: `ch-gaussiennes.tex:308–312`. This module applies Mathlib's
one-dimensional Jacobian formula on the positive half-line. It proves the
positive-branch integral identity needed to identify the pushforward density.
The recombination of the positive and negative half-lines into a full law
identity is not included here and is not assumed.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Gaussian

private def squareMap (x : ℝ) : ℝ := x ^ 2

private theorem squareMap_image_Ioi_zero : squareMap '' Ioi (0 : ℝ) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < x at hx
    exact sq_pos_of_pos hx
  · intro hy
    refine ⟨Real.sqrt y, Real.sqrt_pos.2 hy, ?_⟩
    exact Real.sq_sqrt hy.le

private theorem injOn_squareMap_Ioi_zero : InjOn squareMap (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hxy' : x ^ 2 = y ^ 2 := hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  nlinarith [sq_nonneg (x + y)]

private theorem hasDerivWithinAt_squareMap (x : ℝ) (s : Set ℝ) :
    HasDerivWithinAt squareMap (2 * x) s x := by
  change HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) s x
  convert (hasDerivAt_pow 2 x).hasDerivWithinAt using 1 <;> ring

/-- Pointwise form of the positive-branch Jacobian identity: the source
Gaussian density is the square-map Jacobian times half the target Gamma
density at the squared coordinate. -/
private theorem gaussianPDFReal_eq_squareJacobian_mul_halfGamma
    {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x = (2 * x) * (gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) / 2) := by
  have hsq := squareNormalChangeOfVariablesDensity_eq_gammaPDFReal (x ^ 2) (sq_pos_of_pos hx)
  simp only [squareNormalChangeOfVariablesDensity, ite_eq_left (sq_pos_of_pos hx)] at hsq
  rw [Real.sqrt_sq hx.le] at hsq
  have hsymm : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal_def]
  rw [hsymm] at hsq
  have hsum : gaussianPDFReal 0 1 x / (2 * x) +
      gaussianPDFReal 0 1 x / (2 * x) = gaussianPDFReal 0 1 x / x := by ring
  rw [hsum] at hsq
  have hxne : x ≠ 0 := ne_of_gt hx
  have hmul : gaussianPDFReal 0 1 x = x * gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) := by
    field_simp at hsq ⊢
    nlinarith [hsq]
  calc
    gaussianPDFReal 0 1 x = x * gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) := hmul
    _ = (2 * x) * (gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) / 2) := by ring

/-- The change-of-variables formula on the positive half-line. For every
measurable target set, its positive preimage under squaring has Gaussian mass
equal to the integral of half the Gamma(1/2, 1/2) density on the positive
target set. This is a setwise integral theorem, not a postulated
distributional identity. -/
theorem lintegral_gaussianPDF_square_preimage_Ioi_eq_halfGamma
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ x in squareMap ⁻¹' B ∩ Ioi (0 : ℝ), gaussianPDF 0 1 x =
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := by
  let s : Set ℝ := squareMap ⁻¹' B ∩ Ioi (0 : ℝ)
  have hs : MeasurableSet s := (hB.preimage (by fun_prop [squareMap])).inter measurableSet_Ioi
  have hf' : ∀ x ∈ s, HasDerivWithinAt squareMap (2 * x) s x := by
    intro x hx
    exact hasDerivWithinAt_squareMap x s
  have hInj : InjOn squareMap s := fun x hx y hy hxy =>
    injOn_squareMap_Ioi_zero hx.2 hy.2 hxy
  have hImage : squareMap '' s = B ∩ Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hBsq, hx⟩, rfl⟩
      change 0 < x at hx
      exact ⟨hBsq, by simpa [squareMap] using sq_pos_of_pos hx⟩
    · rintro ⟨hyB, hy⟩
      refine ⟨Real.sqrt y, ⟨?_, Real.sqrt_pos.2 hy⟩, ?_⟩
      · simpa [squareMap, Real.sq_sqrt hy.le] using hyB
      · exact Real.sq_sqrt hy.le
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hs hf' hInj
    (fun y => if 0 < y then ENNReal.ofReal
      (gammaPDFReal (1 / 2) (1 / 2) y / 2) else 0)
  rw [hImage] at hJac
  have hIntegrands : (fun x => gaussianPDF 0 1 x) =ᵐ[Measure.restrict volume s]
      (fun x => ENNReal.ofReal |2 * x| *
        (if 0 < squareMap x then ENNReal.ofReal
          (gammaPDFReal (1 / 2) (1 / 2) (squareMap x) / 2) else 0)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hxpos : 0 < x := hx.2
    have hsqpos : 0 < squareMap x := sq_pos_of_pos hxpos
    have hReal := gaussianPDFReal_eq_squareJacobian_mul_halfGamma hxpos
    have hOfReal := congrArg ENNReal.ofReal hReal
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * x)] at hOfReal
    change ENNReal.ofReal (gaussianPDFReal 0 1 x) = _
    have h2x : 0 < 2 * x := by positivity
    rw [abs_of_pos h2x, ite_eq_left (by simpa [squareMap] using hsqpos)]
    simpa [squareMap, gaussianPDF] using hOfReal
  have hSourceJac :
      ∫⁻ x in s, gaussianPDF 0 1 x =
        ∫⁻ x in s, ENNReal.ofReal |2 * x| *
          (if 0 < squareMap x then ENNReal.ofReal
            (gammaPDFReal (1 / 2) (1 / 2) (squareMap x) / 2) else 0) :=
    lintegral_congr_ae hIntegrands
  have hTarget :
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
          (if 0 < y then ENNReal.ofReal
            (gammaPDFReal (1 / 2) (1 / 2) y / 2) else 0) =
        ∫⁻ y in B ∩ Ioi (0 : ℝ),
          ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ioi)] with y hy
    have hypos : 0 < y := hy.2
    rw [ite_eq_left hypos]
  calc
    ∫⁻ x in squareMap ⁻¹' B ∩ Ioi (0 : ℝ), gaussianPDF 0 1 x =
        ∫⁻ x in s, gaussianPDF 0 1 x := by rfl
    _ = ∫⁻ x in s, ENNReal.ofReal |2 * x| *
        (if 0 < squareMap x then ENNReal.ofReal
          (gammaPDFReal (1 / 2) (1 / 2) (squareMap x) / 2) else 0) := hSourceJac
    _ = ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := hJac.symm.trans hTarget

end ProSto.Gaussian
