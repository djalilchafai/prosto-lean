import ProSto.Martingales.DoobMaximalSourceFinite

/-! Finite maxima of actual L2 coordinates remain L2. This technical
integrability fact requires no martingale premise. -/
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

theorem stableLevy_finite_maximum_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ doobFiniteMaximum (fun j ω => |Y j ω|) N ω :=
  (abs_nonneg (Y 0 ω)).trans (doobSource_coordinate_le_maximum (fun j ω => |Y j ω|) ω 0 N (Nat.zero_le _))

theorem stableLevy_finite_maximum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (Y j)) (N : ℕ) :
    Measurable (doobFiniteMaximum (fun j ω => |Y j ω|) N) := by
  induction N with
  | zero => exact (hm 0).abs
  | succ N ih => exact ih.max (hm (N+1)).abs

theorem stableLevy_finite_maximum_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (Y j)) (hLp : ∀ j, MemLp (Y j) 2 P) (N : ℕ) :
    MemLp (doobFiniteMaximum (fun j ω => |Y j ω|) N) 2 P := by
  induction N with
  | zero => simpa only [doobFiniteMaximum,Real.norm_eq_abs] using (hLp 0).norm
  | succ N ih =>
    apply (ih.add (hLp (N+1)).norm).of_le (stableLevy_finite_maximum_measurable Y hm (N+1)).aestronglyMeasurable
    filter_upwards [] with ω
    have h0 := stableLevy_finite_maximum_nonneg Y N ω
    have h1 := abs_nonneg (Y (N+1) ω)
    change abs (max (doobFiniteMaximum (fun j ω => |Y j ω|) N ω) (abs (Y (N+1) ω))) ≤
      |doobFiniteMaximum (fun j ω => |Y j ω|) N ω+‖Y (N+1) ω‖|
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_of_le_left h0),abs_of_nonneg (add_nonneg h0 h1)]
    exact max_le (le_add_of_nonneg_right h1) (le_add_of_nonneg_left h0)

theorem stableLevy_finite_maximum_le {Ω : Type*} (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (B : ℝ)
    (hB : ∀ j ≤ N, |Y j ω| ≤ B) : doobFiniteMaximum (fun j ω => |Y j ω|) N ω ≤ B := by
  induction N with
  | zero => exact hB 0 (by omega)
  | succ N ih => exact max_le (ih (fun j hj => hB j (by omega))) (hB (N+1) le_rfl)

end ProSto.Basics
