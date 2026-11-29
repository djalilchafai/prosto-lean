import ProSto.Brownian.LLIGaussianMillsLower

/-! Both sides of Mills' inequality and their actual Gaussian-tail interpretation. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

def gaussianMaximumGumbelTail (x : ℝ) : ℝ := ∫ u in Ioi x, gaussianPDFReal 0 1 u

theorem gaussianMaximumGumbelTail_nonneg (x : ℝ) : 0 ≤ gaussianMaximumGumbelTail x :=
  integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

theorem gaussianMaximumGumbelTail_probability (x : ℝ) :
    (gaussianReal 0 1) (Ioi x) = ENNReal.ofReal (gaussianMaximumGumbelTail x) :=
  gaussianReal_apply_eq_integral 0 (by norm_num) (Ioi x)

theorem gaussianMaximumGumbelTail_real (x : ℝ) :
    (gaussianReal 0 1).real (Ioi x) = gaussianMaximumGumbelTail x := by
  rw [measureReal_def,gaussianMaximumGumbelTail_probability,
    ENNReal.toReal_ofReal (gaussianMaximumGumbelTail_nonneg x)]

theorem gaussianMaximumGumbel_mills_upper (x : ℝ) (hx : 0 < x) :
    gaussianMaximumGumbelTail x ≤ gaussianPDFReal 0 1 x/x := by
  have hw := ProSto.Brownian.lliGaussianMillsWeight_integral x hx
  have hφ := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi x)
  have hh := integral_mono_ae hφ hw.1 (Eventually.of_forall fun u => by
    change gaussianPDFReal 0 1 u ≤ (1+1/u^2)*gaussianPDFReal 0 1 u
    nlinarith [one_div_nonneg.mpr (sq_nonneg u),gaussianPDFReal_nonneg 0 1 u])
  exact hh.trans_eq hw.2

theorem gaussianMaximumGumbel_mills_lower (x : ℝ) (hx : 0 < x) :
    x*gaussianPDFReal 0 1 x/(x^2+1) ≤ gaussianMaximumGumbelTail x :=
  ProSto.Brownian.lli_gaussian_mills_lower x hx

theorem gaussianMaximumGumbel_mills_ratio_bounds (x : ℝ) (hx : 0 < x) :
    x^2/(x^2+1) ≤ gaussianMaximumGumbelTail x/(gaussianPDFReal 0 1 x/x) ∧
      gaussianMaximumGumbelTail x/(gaussianPDFReal 0 1 x/x) ≤ 1 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x (by norm_num)
  have hd : 0 < gaussianPDFReal 0 1 x/x := div_pos hφ hx
  constructor
  · apply (le_div_iff₀ hd).mpr
    convert gaussianMaximumGumbel_mills_lower x hx using 1 <;> field_simp
  · exact (div_le_one hd).mpr (gaussianMaximumGumbel_mills_upper x hx)

theorem gaussianMaximumGumbel_mills_ratio_tendsto :
    Tendsto (fun x : ℝ => gaussianMaximumGumbelTail x/(gaussianPDFReal 0 1 x/x))
      atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => 1/x^2) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  have hl : Tendsto (fun x : ℝ => x^2/(x^2+1)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).add hi) (by norm_num)
    change Tendsto (fun x : ℝ => 1/(1+1/x^2)) atTop (𝓝 (1/(1+(0:ℝ)))) at hh
    norm_num only [add_zero,div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  apply hl.squeeze' (tendsto_const_nhds (x := (1:ℝ)))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (gaussianMaximumGumbel_mills_ratio_bounds x hx).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (gaussianMaximumGumbel_mills_ratio_bounds x hx).2

end ProSto.Gaussian
