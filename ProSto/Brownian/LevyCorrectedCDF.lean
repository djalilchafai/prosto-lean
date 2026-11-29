import ProSto.Brownian.LevyGaussianTailCDF
import ProSto.Brownian.BmdensActualHittingDensity

/-! Labelled correction of the archived CDF at ch-brownien.tex:1236–1237.
The actual inverse-square law has CDF 2(1-Phi(|a|/sqrt(t))) for a≠0,t>0;
the zero-level atom and nonpositive times are handled separately. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def levyGaussianInverseLaw (a : ℝ) : Measure ℝ := (gaussianReal 0 1).map (levyInverseSquare a)

instance levyGaussianInverseLaw_probability (a : ℝ) : IsProbabilityMeasure (levyGaussianInverseLaw a) := by
  unfold levyGaussianInverseLaw; infer_instance

def levyCorrectedCDF (a t : ℝ) : ℝ :=
  if a=0 then (if 0≤t then 1 else 0)
  else if t≤0 then 0 else 2*(1-cdf (gaussianReal 0 1) (|a|/Real.sqrt t))

theorem levyGaussian_nonzero_ae : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  apply ae_iff.mpr
  simpa using (measure_singleton (μ := gaussianReal 0 1) (0 : ℝ))

theorem levyGaussianInverseLaw_cdf_positive (a t : ℝ) (ha : a≠0) (ht : 0<t) :
    cdf (levyGaussianInverseLaw a) t = 2*(1-cdf (gaussianReal 0 1) (|a|/Real.sqrt t)) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he : (levyInverseSquare a) ⁻¹' Iic t =ᵐ[gaussianReal 0 1]
      {x : ℝ | |a|/Real.sqrt t ≤ |x|} := by
    filter_upwards [levyGaussian_nonzero_ae] with x hx
    apply propext
    change a^2/x^2 ≤ t ↔ |a|/Real.sqrt t ≤ |x|
    have hh := bmdens_inverse_square_threshold |a| x t (abs_nonneg a) ht hx
    rw [sq_abs] at hh
    rw [← hh, abs_mul, abs_of_nonneg hs.le, div_le_iff₀ hs, mul_comm (|x|)]
  rw [cdf_eq_real, levyGaussianInverseLaw, map_measureReal_apply (by unfold levyInverseSquare; fun_prop) measurableSet_Iic,
    measureReal_congr he]
  exact levyGaussian_abs_tail _ (div_pos (abs_pos.mpr ha) hs)

theorem levyGaussianInverseLaw_cdf_nonpositive (a t : ℝ) (ha : a≠0) (ht : t≤0) :
    cdf (levyGaussianInverseLaw a) t = 0 := by
  have he : (levyInverseSquare a) ⁻¹' Iic t =ᵐ[gaussianReal 0 1] ∅ := by
    filter_upwards [levyGaussian_nonzero_ae] with x hx
    apply propext
    change (a^2/x^2 ≤ t) ↔ False
    exact iff_false_intro (not_le_of_gt (ht.trans_lt (div_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hx))))
  rw [cdf_eq_real, levyGaussianInverseLaw, map_measureReal_apply (by unfold levyInverseSquare; fun_prop) measurableSet_Iic,
    measureReal_congr he, measureReal_empty]

theorem levyGaussianInverseLaw_zero : levyGaussianInverseLaw 0 = Measure.dirac (0 : ℝ) := by
  have he : levyInverseSquare 0 = (fun _ : ℝ => (0 : ℝ)) := by
    funext x; simp [levyInverseSquare]
  rw [levyGaussianInverseLaw, he]
  simp

theorem levyGaussianInverseLaw_cdf (a t : ℝ) : cdf (levyGaussianInverseLaw a) t = levyCorrectedCDF a t := by
  by_cases ha : a=0
  · subst a
    rw [levyGaussianInverseLaw_zero, cdf_eq_real]
    by_cases ht : 0≤t <;> simp [levyCorrectedCDF, ht, measureReal_def ]
  · by_cases ht : t≤0
    · simpa [levyCorrectedCDF, ha, ht] using levyGaussianInverseLaw_cdf_nonpositive a t ha ht
    · simpa [levyCorrectedCDF, ha, ht] using levyGaussianInverseLaw_cdf_positive a t ha (lt_of_not_ge ht)

/-- Corrected CDF of the actual first hit, under the already printed complete-filtration convention. -/
theorem brownian_actual_hitting_cdf_corrected {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a t : ℝ) : cdf (P.map (brownianLevelHittingReal B a)) t = levyCorrectedCDF a t := by
  have hl := bmdens_inverse_square_law P F hcomplete B hB hm a
  have hmarg := (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  have he : P.map (fun ω => a^2/(B 1 ω)^2) = levyGaussianInverseLaw a := by
    rw [levyGaussianInverseLaw, ← hmarg, Measure.map_map (by unfold levyInverseSquare; fun_prop) (hm 1)]
    rfl
  rw [hl, he]
  exact levyGaussianInverseLaw_cdf a t

end ProSto.Brownian
