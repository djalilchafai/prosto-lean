import ProSto.Brownian.DonskerIidPartialMoments
import ProSto.Brownian.MBSLLNGridMartingale
import ProSto.Brownian.MBSLLNGridDoobBound
import ProSto.Martingales.DoobMaximalSourceFinite

/-! The genuine finite maximum L² estimate for the original iid partial
sums, by their actual martingale and finite-horizon Doob inequality. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Martingales
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerDiscreteMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|) N ω

theorem donskerDiscreteMaximum_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ donskerDiscreteMaximum X N ω :=
  (abs_nonneg (centeredIncrementPartialSum X 0 ω)).trans
    (doobSource_coordinate_le_maximum (fun j ω => |centeredIncrementPartialSum X j ω|)
      ω 0 N (Nat.zero_le N))

theorem donskerDiscreteMaximum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (N : ℕ) :
    Measurable (donskerDiscreteMaximum X N) := by
  have hM (j : ℕ) : Measurable (centeredIncrementPartialSum X j) := by
    exact (Finset.stronglyMeasurable_sum (Finset.range (j+1))
      (fun k _ => (hm k).stronglyMeasurable)).measurable
  induction N with
  | zero => exact (hM 0).abs
  | succ N ih => exact ih.max (hM (N+1)).abs

theorem donskerDiscreteMaximum_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (hLp : ∀ k, MemLp (X k) 2 P) (N : ℕ) : MemLp (donskerDiscreteMaximum X N) 2 P := by
  have hM (j : ℕ) : MemLp (centeredIncrementPartialSum X j) 2 P := by
    change MemLp (fun ω => (∑ k ∈ Finset.range (j+1), X k) ω) 2 P
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ (fun k _ => hLp k)
  induction N with
  | zero =>
    convert (hM 0).norm using 1
    funext ω
    simp only [donskerDiscreteMaximum, doobFiniteMaximum, Real.norm_eq_abs]
  | succ N ih =>
    have hb := ih.add (hM (N+1)).norm
    apply hb.of_le (donskerDiscreteMaximum_measurable X hm (N+1)).aestronglyMeasurable
    filter_upwards [] with ω
    have ha := donskerDiscreteMaximum_nonneg X N ω
    have hc := abs_nonneg (centeredIncrementPartialSum X (N+1) ω)
    change |max (donskerDiscreteMaximum X N ω) (abs (centeredIncrementPartialSum X (N+1) ω))| ≤
      |donskerDiscreteMaximum X N ω + ‖centeredIncrementPartialSum X (N+1) ω‖|
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left ha), abs_of_nonneg (add_nonneg ha hc)]
    exact max_le (le_add_of_nonneg_right hc) (le_add_of_nonneg_left ha)

theorem donskerDiscreteMaximum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (N : ℕ) :
    (∫ ω, (donskerDiscreteMaximum X N ω)^2 ∂P) ≤ 4*((N : ℝ)+1)*Var[X 0; P] := by
  have hLp (j : ℕ) : MemLp (X j) 2 P := (heq j).memLp_iff.mpr hL2
  have hM := centered_independent_increments_partial_sum_martingale P X
    (fun n => (hm n).stronglyMeasurable) hi (fun n => (hLp n).integrable (by norm_num))
    (fun n => (heq n).integral_eq.trans hc)
  have hMLp : MemLp (centeredIncrementPartialSum X N) 2 P := by
    change MemLp (fun ω => (∑ j ∈ Finset.range (N+1), X j) ω) 2 P
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ (fun j _ => hLp j)
  have hMInt := (memLp_two_iff_integrable_sq hMLp.aestronglyMeasurable).mp hMLp
  have hb := finite_grid_doob_l2_bound P _ _ hM N hMInt
  have hmoment : (∫ ω, (centeredIncrementPartialSum X N ω)^2 ∂P) =
      ((N : ℝ)+1)*Var[X 0; P] := by
    simpa only [centeredIncrementPartialSum, donskerPartialSum, Finset.sum_apply, Nat.cast_add, Nat.cast_one] using
      donskerPartialSum_second_moment P X hm hi heq hL2 hc (N+1)
  rw [hmoment] at hb
  simpa only [donskerDiscreteMaximum, mul_assoc] using hb

end ProSto.Brownian
