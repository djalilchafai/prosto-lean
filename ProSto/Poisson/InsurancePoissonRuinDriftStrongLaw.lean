import ProSto.Poisson.InsurancePoissonRuinFullSourceTheorem
import ProSto.Poisson.PpsSourceLongTimeStrongLaw
import Mathlib.Topology.Algebra.Order.Field

/-!
# Actual insurance embedded-walk drift

Source: examen-prosto-2025-2026.tex:105–119,133–137. The SLLN of the actual
claims and actual arrival waits gives the embedded-walk average. This is a
stage toward all three drift regimes; it does not supply the critical LIL.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinDrift_walk_average
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hiE : iIndepFun E P)
    (hiX : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : Integrable (X 0) P) (p : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) p n/(n:ℝ))
      atTop (𝓝 ((∫ ω, X 0 ω ∂P)-p/rate)) := by
  filter_upwards [(ProSto.Martingales.iidStrongLaw_reverse_source X hX hiX hident hInt).1,
    sourcePoisson_arrival_ratio_ae P E hE rate hr hlaw hiE] with ω hclaim hwait
  have h := hclaim.sub (hwait.const_mul p)
  simpa only [insuranceRuinWalk_eq_sum_sub_arrival, sub_div, mul_div_assoc,
    mul_one_div] using h

/-- The positive drift regime forces the actual embedded walk to +∞. -/
theorem insuranceRuinDrift_walk_atTop
    (w X : ℕ → ℝ) (p b : ℝ) (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => insuranceRuinWalk w X p n/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (insuranceRuinWalk w X p) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm := hn.atTop_mul_pos hb h
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- For the safety regime the actual embedded walk tends to −∞. -/
theorem insuranceRuinDrift_walk_atBot
    (w X : ℕ → ℝ) (p b : ℝ) (hb : b < 0)
    (h : Tendsto (fun n : ℕ => insuranceRuinWalk w X p n/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (insuranceRuinWalk w X p) atTop atBot := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm := hn.atTop_mul_neg hb h
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

end ProSto.Poisson
