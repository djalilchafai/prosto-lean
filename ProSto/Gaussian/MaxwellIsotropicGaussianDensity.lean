import ProSto.Gaussian.MaxwellRadialDensityNormalization
import ProSto.Gaussian.MaxwellRadialProfileNegativeCoefficient
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Maxwell profile as a product of isotropic Gaussian densities

Source: `ch-gaussiennes.tex:424–425`. For `a<0`, the scale is
`σ²=-1/(2a)`. This file proves the pointwise density factorization into the
one-dimensional Gaussian density with that variance, then checks the
corresponding measure identity on measurable rectangles to identify the law
with the explicit product of the coordinate Gaussian measures.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The positive variance `-1/(2a)` from the source's exponential profile. -/
noncomputable def maxwellIsotropicVariance (a : ℝ) (ha : a < 0) : NNReal :=
  ⟨-1 / (2 * a), by
    have hden : 0 < -2 * a := by nlinarith
    have heq : -1 / (2 * a) = 1 / (-2 * a) := by field_simp
    rw [heq]
    positivity⟩

/-- With the source normalization, the radial exponential density is the
product of the one-dimensional `N(0,σ²)` densities at every point. -/
theorem maxwell_radial_density_eq_product_gaussianPDF
    {n : ℕ} (_hn : 2 ≤ n) (a b : ℝ) (ha : a < 0)
    (hNorm : Real.exp b = ((-a / Real.pi) ^ ((n : ℝ) / 2)))
    (x : Fin n → ℝ) :
    Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) =
      ∏ i : Fin n,
        gaussianPDFReal 0 (maxwellIsotropicVariance a ha) (x i) := by
  let q : ℝ := -a / Real.pi
  have hq : 0 < q := by dsimp [q]; exact div_pos (neg_pos.mpr ha) Real.pi_pos
  have hv : (maxwellIsotropicVariance a ha : ℝ) = -1 / (2 * a) := rfl
  have hpdf (i : Fin n) :
      gaussianPDFReal 0 (maxwellIsotropicVariance a ha) (x i) =
        Real.sqrt q * Real.exp (a * (x i) ^ 2) := by
    rw [gaussianPDFReal_def]
    dsimp [q]
    rw [hv]
    have hexp : -(x i - 0) ^ 2 / (2 * (-1 / (2 * a))) = a * (x i) ^ 2 := by
      field_simp
      ring
    rw [hexp]
    have hroot :
        (Real.sqrt (2 * Real.pi * (-1 / (2 * a))))⁻¹ =
          Real.sqrt (-a / Real.pi) := by
      have hA : 0 < Real.pi / (-a) := div_pos Real.pi_pos (neg_pos.mpr ha)
      have hB : 0 < -a / Real.pi := div_pos (neg_pos.mpr ha) Real.pi_pos
      have hrootA : 2 * Real.pi * (-1 / (2 * a)) = Real.pi / (-a) := by
        field_simp [ha.ne']
      rw [hrootA]
      have hprod :
          Real.sqrt (Real.pi / (-a)) * Real.sqrt (-a / Real.pi) = 1 := by
        rw [← Real.sqrt_mul (le_of_lt hA)]
        have hmul : (Real.pi / (-a)) * (-a / Real.pi) = 1 := by
          field_simp [Real.pi_pos.ne', ha.ne']
          exact mul_inv_cancel₀ (Ne.symm ha.ne')
        rw [hmul, Real.sqrt_one]
      have hprod' :
          Real.sqrt (-a / Real.pi) * Real.sqrt (Real.pi / (-a)) = 1 := by
        rw [mul_comm]
        exact hprod
      exact (eq_inv_of_mul_eq_one_left hprod').symm
    rw [hroot]
  rw [Real.exp_add, hNorm]
  rw [Finset.prod_congr rfl fun i _ => hpdf i]
  have hsqrtpow : Real.sqrt q ^ n = q ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    ring
  have hProductFactor :
      ∏ i : Fin n, (Real.sqrt q * Real.exp (a * (x i) ^ 2)) =
        q ^ ((n : ℝ) / 2) *
          Real.exp (a * (∑ i : Fin n, (x i) ^ 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.mul_sum, ← Real.exp_sum, Fintype.card_fin, hsqrtpow]
  rw [hProductFactor]
  ring

private theorem lintegral_fin_pi_prod
    {n : ℕ} (μ : Fin n → Measure ℝ) (f : Fin n → ℝ → ENNReal)
    [∀ i, SigmaFinite (μ i)] (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      let μ' : Fin (n + 1) → Measure ℝ := μ
      have hsplit := measurePreserving_piFinSuccAbove μ' 0
      rw [← hsplit.symm.lintegral_comp (by fun_prop)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
        Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      have hleft : AEMeasurable (f 0) (μ' 0) := (hf 0).aemeasurable
      have hright : AEMeasurable
          (fun x : Fin n → ℝ => ∏ i, f (Fin.succ i) (x i))
          (Measure.pi (fun j => μ' (Fin.succ j))) := by
        have hmeas : Measurable
            (fun x : Fin n → ℝ => ∏ i, f (Fin.succ i) (x i)) := by
          apply Finset.measurable_prod Finset.univ
          intro i hi
          exact (hf (Fin.succ i)).comp (measurable_pi_apply i)
        exact hmeas.aemeasurable
      rw [lintegral_prod_mul hleft hright]
      rw [ih (fun i => μ' (Fin.succ i)) (fun i => f (Fin.succ i))
        (fun i => hf (Fin.succ i))]

/-- The finite product of centered one-dimensional Gaussian laws has its
coordinatewise product density. -/
theorem gaussianReal_product_has_density
    (n : ℕ) (v : NNReal) (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 v) =
      volume.withDensity (fun x : Fin n → ℝ =>
        ∏ i, gaussianPDF 0 v (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _
    (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  rw [volume_pi]
  rw [← lintegral_indicator
    (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  have hfactor (x : Fin n → ℝ) :
      Set.indicator (Set.pi Set.univ s)
          (fun x => ∏ i, gaussianPDF 0 v (x i)) x =
        ∏ i, (s i).indicator (fun y => gaussianPDF 0 v y) (x i) := by
    by_cases hx : x ∈ Set.pi Set.univ s
    · have hx' : ∀ i, x i ∈ s i := by simpa using hx
      simp [hx']
    · have hx' : ∃ i, x i ∉ s i := by
        rw [Set.mem_pi] at hx
        simpa using hx
      rcases hx' with ⟨i, hi⟩
      have hprod :
          ∏ i, (s i).indicator (fun y => gaussianPDF 0 v y) (x i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [Set.indicator, hi]
      simpa [Set.indicator, hx] using hprod.symm
  rw [lintegral_congr_ae (ae_of_all _ hfactor)]
  rw [lintegral_fin_pi_prod (fun _ => volume)
    (fun i => (s i).indicator (fun y => gaussianPDF 0 v y))]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [lintegral_indicator (hs i)]
    rw [gaussianReal_of_var_ne_zero 0 (v := v) hv]
    rw [withDensity_apply _ (hs i)]
  · intro i
    exact (measurable_gaussianPDF 0 v).indicator (hs i)

/-- The probability measure with Maxwell's density is exactly the finite
product of its one-dimensional `N(0,σ²)` coordinate laws. The rectangle
calculation is the product-measure characterization; in particular, the
independent coordinate representation is explicit. -/
theorem maxwell_radial_density_measure_eq_pi_gaussianReal
    {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (ha : a < 0)
    (hNorm : Real.exp b = ((-a / Real.pi) ^ ((n : ℝ) / 2))) :
    volume.withDensity
        (fun x : Fin n → ℝ => ENNReal.ofReal
          (Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b))) =
      Measure.pi (fun _ : Fin n =>
        gaussianReal 0 (maxwellIsotropicVariance a ha)) := by
  classical
  let v := maxwellIsotropicVariance a ha
  let profile : (Fin n → ℝ) → ℝ := fun x =>
    Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)
  have hFactor (x : Fin n → ℝ) : profile x =
      ∏ i : Fin n, gaussianPDFReal 0 v (x i) := by
    exact maxwell_radial_density_eq_product_gaussianPDF hn a b ha hNorm x
  have hvValue : (v : ℝ) = -1 / (2 * a) := rfl
  have hv : v ≠ 0 := by
    have hvpos : 0 < (v : ℝ) := by
      rw [hvValue]
      have hden : 0 < -2 * a := by nlinarith
      have heq : -1 / (2 * a) = 1 / (-2 * a) := by field_simp
      rw [heq]
      positivity
    intro hzero
    have hzero' : (v : ℝ) = 0 := congrArg (fun z : NNReal => (z : ℝ)) hzero
    rw [hzero'] at hvpos
    exact (lt_irrefl 0 hvpos)
  calc
    volume.withDensity (fun x => ENNReal.ofReal (profile x)) =
        volume.withDensity (fun x => ∏ i : Fin n, gaussianPDF 0 v (x i)) := by
      congr 1
      funext x
      rw [hFactor]
      rw [ENNReal.ofReal_prod_of_nonneg]
      · simp [gaussianPDF]
      · intro i hi
        exact gaussianPDFReal_nonneg 0 v (x i)
    _ = Measure.pi (fun _ : Fin n => gaussianReal 0 v) :=
      (gaussianReal_product_has_density n v hv).symm

end ProSto.Gaussian
