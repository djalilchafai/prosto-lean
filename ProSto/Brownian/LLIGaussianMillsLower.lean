import ProSto.Brownian.GaussianAffineTailIntegral

/-! The Gaussian Mills lower bound invoked in the source LLIMB proof.
It follows by differentiating φ(x)/x, integrating its negative derivative,
and bounding the reciprocal-square factor. No Gaussian-tail contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliGaussianMillsWeight (x : ℝ) : ℝ :=
  (1+1/x^2)*gaussianPDFReal 0 1 x

lemma lliGaussianMillsWeight_nonneg (x : ℝ) : 0 ≤ lliGaussianMillsWeight x := by
  unfold lliGaussianMillsWeight
  exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)

lemma lliGaussianDensityRatio_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun u => gaussianPDFReal 0 1 u/u) (-lliGaussianMillsWeight x) x := by
  have hh := (gaussianPDFReal_zero_hasDerivAt 1 (by norm_num) x).div (hasDerivAt_id x) hx.ne'
  convert hh using 1
  · rfl
  · unfold lliGaussianMillsWeight
    simp only [NNReal.coe_one, div_one, id_eq]
    field_simp
    ring

lemma lliGaussianDensityRatio_tendsto :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x/x) atTop (𝓝 0) := by
  have hφ := gaussianPDFReal_zero_tendsto_atTop 1 (by norm_num)
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [div_eq_mul_inv, mul_zero] using hφ.mul hi

lemma lliGaussianMillsWeight_integral (x : ℝ) (hx : 0 < x) :
    IntegrableOn lliGaussianMillsWeight (Ioi x) ∧
      (∫ u in Ioi x, lliGaussianMillsWeight u) = gaussianPDFReal 0 1 x/x := by
  have hd : ∀ u ∈ Ici x, HasDerivAt (fun z => gaussianPDFReal 0 1 z/z)
      (-lliGaussianMillsWeight u) u := fun u hu => lliGaussianDensityRatio_hasDerivAt u (hx.trans_le hu)
  have hn : ∀ u ∈ Ioi x, -lliGaussianMillsWeight u ≤ 0 :=
    fun u _ => neg_nonpos.mpr (lliGaussianMillsWeight_nonneg u)
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd hn lliGaussianDensityRatio_tendsto
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn lliGaussianDensityRatio_tendsto
  refine ⟨?_, ?_⟩
  · convert hi.neg using 1
    ext u
    exact (neg_neg _).symm
  · rw [integral_neg] at he
    linarith

/-- The exact lower side of the source footnote's Mills ratio inequality. -/
theorem lli_gaussian_mills_lower (x : ℝ) (hx : 0 < x) :
    x*gaussianPDFReal 0 1 x/(x^2+1) ≤ ∫ u in Ioi x, gaussianPDFReal 0 1 u := by
  have hw := lliGaussianMillsWeight_integral x hx
  have hφ := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi x)
  have hj := hφ.const_mul (1+1/x^2)
  have hb : lliGaussianMillsWeight ≤ᵐ[volume.restrict (Ioi x)]
      (fun u => (1+1/x^2)*gaussianPDFReal 0 1 u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change x < u at hu
    have hu0 : 0 < u := hx.trans hu
    have hs : x^2 ≤ u^2 := by nlinarith
    have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hx) hs
    have hcoeff : 1+1/u^2 ≤ 1+1/x^2 := by linarith [hinv]
    exact mul_le_mul_of_nonneg_right hcoeff (gaussianPDFReal_nonneg _ _ _)
  have hi := integral_mono_ae hw.1 hj hb
  rw [hw.2, integral_const_mul] at hi
  have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg x)
  have hl : (gaussianPDFReal 0 1 x/x)*x^2 = x*gaussianPDFReal 0 1 x := by field_simp
  have hr : ((1+1/x^2)*(∫ u in Ioi x, gaussianPDFReal 0 1 u))*x^2 =
      (x^2+1)*(∫ u in Ioi x, gaussianPDFReal 0 1 u) := by field_simp
  rw [hl,hr] at hm
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < x^2+1)).mpr (by simpa only [mul_comm] using hm)

/-- The simplified Mills lower bound used in the printed LIL divergence step. -/
theorem lli_gaussian_mills_lower_half (x : ℝ) (hx : 1 ≤ x) :
    gaussianPDFReal 0 1 x/(2*x) ≤ ∫ u in Ioi x, gaussianPDFReal 0 1 u := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hf : 1/(2*x) ≤ x/(x^2+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hf (gaussianPDFReal_nonneg 0 1 x)
  calc
    gaussianPDFReal 0 1 x/(2*x) = (1/(2*x))*gaussianPDFReal 0 1 x := by ring
    _ ≤ (x/(x^2+1))*gaussianPDFReal 0 1 x := hm
    _ = x*gaussianPDFReal 0 1 x/(x^2+1) := by ring
    _ ≤ _ := lli_gaussian_mills_lower x hx0

/-- Probability-measure form, with the source non-strict Gaussian tail. -/
theorem lli_gaussian_tail_lower (x : ℝ) (hx : 1 ≤ x) :
    ENNReal.ofReal (gaussianPDFReal 0 1 x/(2*x)) ≤ (gaussianReal 0 1) (Ici x) := by
  have hi := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi x)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi x)] gaussianPDFReal 0 1 :=
    Eventually.of_forall (fun _ => gaussianPDFReal_nonneg _ _ _)
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  have hsets : (volume : Measure ℝ).restrict (Ici x) = volume.restrict (Ioi x) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), withDensity_apply _ measurableSet_Ici,
    gaussianPDF_def, hsets, ← he]
  exact ENNReal.ofReal_le_ofReal (lli_gaussian_mills_lower_half x hx)
end ProSto.Brownian
