import ProSto.Gaussian.DarmoisSkitovichSmoothDifferenceDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative finite-difference bounds from actual derivatives on a
compact interval. These will control the positive trigonometric kernels
used to recover moments from local characteristic-function data.
-/

open Set

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_iterated_difference_bound
    (F : ℕ → ℝ → ℝ) (hF : ∀ n x, HasDerivAt (F n) (F (n+1) x) x)
    (hs : List ℝ) (R C : ℝ)
    (hbound : ∀ y, |y| ≤ R → |F hs.length y| ≤ C)
    (x : ℝ) (hx : |x| + (hs.map abs).sum ≤ R) :
    |darmoisSkitovichIteratedDifference hs (F 0) x| ≤ C * (hs.map abs).prod := by
  induction hs generalizing F x with
  | nil => simpa using hbound x (by simpa using hx)
  | cons h hs ih =>
    let L := |x| + |h|
    have hxS : x ∈ Icc (-L) L := by
      dsimp [L]
      constructor <;> linarith [le_abs_self x, neg_abs_le x, abs_nonneg h]
    have hxhS : x+h ∈ Icc (-L) L := by
      dsimp [L]
      constructor <;> linarith [le_abs_self x, neg_abs_le x, le_abs_self h, neg_abs_le h]
    have hd (y : ℝ) :
        HasDerivAt (darmoisSkitovichIteratedDifference hs (F 0))
          (darmoisSkitovichIteratedDifference hs (F 1) y) y :=
      darmoisSkitovichIteratedDifference_hasDerivAt (F 0) (F 1) (hF 0) hs y
    have hdb (y : ℝ) (hy : y ∈ Icc (-L) L) :
        |darmoisSkitovichIteratedDifference hs (F 1) y| ≤ C * (hs.map abs).prod := by
      have hyL : |y| ≤ L := abs_le.mpr hy
      have hxy : |y| + (hs.map abs).sum ≤ R := by
        simp only [List.map_cons, List.sum_cons] at hx
        dsimp [L] at hyL
        linarith
      have hh := ih (fun n ↦ F (n+1)) (fun n z ↦ hF (n+1) z)
        (fun z hz ↦ by simpa only [List.length_cons] using hbound z hz) y hxy
      exact hh
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y (_ : y ∈ Icc (-L) L) ↦ (hd y).hasDerivWithinAt)
      (fun y hy ↦ hdb y hy) (convex_Icc (-L) L) hxS hxhS
    simpa only [Real.norm_eq_abs, add_sub_cancel_left,
      darmoisSkitovichIteratedDifference_cons, darmoisSkitovichDifference,
      List.map_cons, List.prod_cons, mul_assoc, mul_comm, mul_left_comm] using hm

end ProSto.Gaussian
