import Mathlib

/-! Signed magnitude measures in the randomized interval embedding for the
finite-variance iid LIL (`examen-prosto-2025-2026.tex:136–137`).

The positive and negative restrictions of the actual target law are pushed
to nonnegative magnitudes. Their first moments agree by genuine centering;
their common first moment is positive when the actual variance is positive.
No embedding, oscillation or LIL conclusion is an input to these lemmas.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILPositiveMagnitude (ν : Measure ℝ) : Measure ℝ≥0 :=
  (ν.restrict (Ioi 0)).map Real.toNNReal

def iidRealLILNegativeMagnitude (ν : Measure ℝ) : Measure ℝ≥0 :=
  (ν.restrict (Iio 0)).map (fun x => Real.toNNReal (-x))

instance iidRealLILPositiveMagnitude_finite (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (iidRealLILPositiveMagnitude ν) := by
  unfold iidRealLILPositiveMagnitude
  infer_instance

instance iidRealLILNegativeMagnitude_finite (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (iidRealLILNegativeMagnitude ν) := by
  unfold iidRealLILNegativeMagnitude
  infer_instance

theorem iidRealLILPositiveMagnitude_moment (ν : Measure ℝ) (p : ℕ) :
    (∫ a : ℝ≥0, (a : ℝ) ^ p ∂iidRealLILPositiveMagnitude ν) =
      ∫ x in Ioi 0, x ^ p ∂ν := by
  rw [iidRealLILPositiveMagnitude, integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.coe_toNNReal x hx.le]

theorem iidRealLILNegativeMagnitude_moment (ν : Measure ℝ) (p : ℕ) :
    (∫ a : ℝ≥0, (a : ℝ) ^ p ∂iidRealLILNegativeMagnitude ν) =
      ∫ x in Iio 0, (-x) ^ p ∂ν := by
  rw [iidRealLILNegativeMagnitude, integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change x < 0 at hx
  rw [Real.coe_toNNReal (-x) (by linarith)]

theorem iidRealLILPositiveMagnitude_mean (ν : Measure ℝ) :
    (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) =
      ∫ x, max x 0 ∂ν := by
  have hh := iidRealLILPositiveMagnitude_moment ν 1
  simp only [pow_one] at hh
  rw [hh, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp [hx, max_eq_left hx.le]
  · simp [hx, max_eq_right (le_of_not_gt hx)]

theorem iidRealLILNegativeMagnitude_mean (ν : Measure ℝ) :
    (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) =
      ∫ x, max (-x) 0 ∂ν := by
  have hh := iidRealLILNegativeMagnitude_moment ν 1
  simp only [pow_one] at hh
  rw [hh, ← integral_indicator measurableSet_Iio]
  congr 1
  funext x
  by_cases hx : x < 0
  · simp [hx, max_eq_left (by linarith : 0 ≤ -x)]
  · simp [hx, max_eq_right (by linarith : -x ≤ 0)]

theorem iidRealLIL_signed_means_equal (ν : Measure ℝ)
    (hi : Integrable (id : ℝ → ℝ) ν) (hc : (∫ x, x ∂ν) = 0) :
    (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) =
      ∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν := by
  rw [iidRealLILPositiveMagnitude_mean, iidRealLILNegativeMagnitude_mean]
  have hh := integral_eq_integral_pos_part_sub_integral_neg_part hi
  simp only [id_eq, Real.coe_toNNReal'] at hh
  rw [hc] at hh
  linarith

theorem iidRealLIL_positive_magnitude_mean_pos (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    0 < ∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν := by
  rw [iidRealLILPositiveMagnitude_mean]
  have hi : Integrable (id : ℝ → ℝ) ν := hL2.integrable (by norm_num)
  have hh := integral_abs_eq_two_mul_integral_posPart_sub_integral hi
  simp only [id_eq, PosPart.posPart, hc, sub_zero] at hh
  by_contra h
  have hzero : (∫ x : ℝ, |x| ∂ν) = 0 := by
    have hn : 0 ≤ ∫ x : ℝ, |x| ∂ν := integral_nonneg (fun x => abs_nonneg x)
    linarith
  have hAE := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => abs_nonneg x) hi.norm).mp hzero
  have hX : (id : ℝ → ℝ) =ᵐ[ν] fun _ => 0 := by
    filter_upwards [hAE] with x hx
    exact abs_eq_zero.mp hx
  have hz : Var[id; ν] = 0 := by
    rw [variance_congr hX, variance_eq_integral (by fun_prop)]
    simp
  linarith

theorem iidRealLILPositiveMagnitude_memLp (ν : Measure ℝ) {p : ℝ≥0∞}
    (h : MemLp (id : ℝ → ℝ) p ν) :
    MemLp (fun a : ℝ≥0 => (a : ℝ)) p (iidRealLILPositiveMagnitude ν) := by
  rw [iidRealLILPositiveMagnitude, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  apply (h.restrict (Ioi 0)).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change x = (x.toNNReal : ℝ)
  exact (Real.coe_toNNReal x hx.le).symm

theorem iidRealLILNegativeMagnitude_memLp (ν : Measure ℝ) {p : ℝ≥0∞}
    (h : MemLp (id : ℝ → ℝ) p ν) :
    MemLp (fun a : ℝ≥0 => (a : ℝ)) p (iidRealLILNegativeMagnitude ν) := by
  rw [iidRealLILNegativeMagnitude, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  apply (h.neg.restrict (Iio 0)).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change x < 0 at hx
  change -x = ((-x).toNNReal : ℝ)
  exact (Real.coe_toNNReal (-x) (by linarith)).symm

theorem iidRealLILPositiveMagnitude_strict (ν : Measure ℝ) :
    ∀ᵐ a ∂iidRealLILPositiveMagnitude ν, 0 < a := by
  rw [iidRealLILPositiveMagnitude, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa using hx

theorem iidRealLILNegativeMagnitude_strict (ν : Measure ℝ) :
    ∀ᵐ a ∂iidRealLILNegativeMagnitude ν, 0 < a := by
  rw [iidRealLILNegativeMagnitude, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change x < 0 at hx
  simpa using (neg_pos.mpr hx)

theorem iidRealLIL_signed_second_moments (ν : Measure ℝ)
    (h : MemLp (id : ℝ → ℝ) 2 ν) :
    (∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILPositiveMagnitude ν) +
      (∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILNegativeMagnitude ν) =
        ∫ x : ℝ, x^2 ∂ν := by
  rw [iidRealLILPositiveMagnitude_moment, iidRealLILNegativeMagnitude_moment]
  have hh := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi h.integrable_sq
  convert hh using 1
  · congr 1
    rw [← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi.compl]
    congr 1
    funext x
    by_cases hx : x < 0
    · simp [hx, hx.le, neg_sq]
    · by_cases hp : 0 < x
      · simp [hx, hp]
      · have hz : x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hx)
        subst x
        simp
  · rfl

end ProSto.Basics
