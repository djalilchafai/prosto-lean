import ProSto.Basics.IidRealLILExcursionSquare

/-! The measurable rational-time excursion square bounds the actual
continuous stopped path at every time. Density is used pointwise, including
the zero and infinite exit-time conventions.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_excursion_square_bounds_stopped_path
    (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) (t : ℝ≥0) :
    ENNReal.ofReal ((z.1 (min (iidRealLILPathExit z) (t : ℝ≥0∞)).toNNReal)^2) ≤
      iidRealLILPathExcursionSquare z := by
  let η := iidRealLILPathExit z
  let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((z.1 (min η ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞)).toNNReal)^2)
  have hc : Continuous (fun u : ℝ≥0 => z.1 (min η (u : ℝ≥0∞)).toNNReal) :=
    iidRealLILStoppedAt_continuous (fun u (w : C(ℝ≥0, ℝ)) => w u)
      (fun w => iidRealLILPathExit (w, z.2)) z.1 z.1.continuous
  have hnn : Continuous (fun r : ℝ => Real.toNNReal r) := by fun_prop
  have hfc : Continuous f := ENNReal.continuous_ofReal.comp ((hc.comp hnn).pow 2)
  have hh : f (t : ℝ) ≤ iidRealLILPathExcursionSquare z :=
    (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))).induction_on (t : ℝ)
      (isClosed_le hfc continuous_const) (fun q => le_iSup_of_le q le_rfl)
  simpa only [f, Real.toNNReal_coe] using hh

theorem iidRealLIL_excursion_bounds_stopped_path
    (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) (hf : iidRealLILPathExcursionSquare z ≠ ∞) (t : ℝ≥0) :
    |z.1 (min (iidRealLILPathExit z) (t : ℝ≥0∞)).toNNReal| ≤
      Real.sqrt (iidRealLILPathExcursionSquare z).toReal := by
  have hh := ENNReal.toReal_mono hf (iidRealLIL_excursion_square_bounds_stopped_path z t)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hs := Real.sq_sqrt (ENNReal.toReal_nonneg (a := iidRealLILPathExcursionSquare z))
  nlinarith [Real.sqrt_nonneg (iidRealLILPathExcursionSquare z).toReal,
    abs_nonneg (z.1 (min (iidRealLILPathExit z) (t : ℝ≥0∞)).toNNReal),
    sq_abs (z.1 (min (iidRealLILPathExit z) (t : ℝ≥0∞)).toNNReal)]

theorem iidRealLIL_excursion_bounds_path_before_exit
    (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) (hf : iidRealLILPathExcursionSquare z ≠ ∞)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ iidRealLILPathExit z) :
    |z.1 t| ≤ Real.sqrt (iidRealLILPathExcursionSquare z).toReal := by
  simpa only [min_eq_right ht, ENNReal.toNNReal_coe] using iidRealLIL_excursion_bounds_stopped_path z hf t

end ProSto.Basics
