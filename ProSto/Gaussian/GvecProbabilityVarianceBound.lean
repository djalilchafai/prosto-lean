import ProSto.Gaussian.GvecFullSourceTheorem
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The probability-only extension mentioned at ch-brownien.tex:1429.
A weakly convergent real Gaussian sequence has bounded actual variances.
Continuity of the limit characteristic function at zero provides a nonzero
frequency whose limiting modulus stays positive. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

theorem gvecProbability_charFun_norm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (t : ℝ) :
    ‖charFun (P.map Y) t‖ = Real.exp (-Var[Y; P] * t^2 / 2) := by
  rw [hY.map_eq_gaussianReal, charFun_gaussianReal, Complex.norm_exp]
  simp [pow_two, Complex.sub_re, Complex.mul_re,
    Real.coe_toNNReal _ (variance_nonneg Y P)]
  ring

theorem gvecProbability_nonzero_frequency
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ t : ℝ, t ≠ 0 ∧ 0 < ‖charFun μ t‖ := by
  have hc := (continuous_charFun (μ := μ)).norm.continuousAt (x := (0 : ℝ))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  refine ⟨δ/2, by positivity, ?_⟩
  have hb := hball (show dist (δ/2) (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ/2)]; linarith)
  have hzero : ‖charFun μ 0‖ = 1 := by simp [charFun_zero]
  rw [hzero, Real.dist_eq] at hb
  have := (abs_lt.mp hb).1
  linarith

theorem gvecProbability_variance_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (y : Ω → ℝ)
    (hY : ∀ n, HasGaussianLaw (Y n) P) (hy : Measurable y)
    (hc : TendstoInMeasure P Y atTop y) :
    ∃ V : ℝ, ∀ n, Var[Y n; P] ≤ V := by
  have hd := hc.tendstoInDistribution (fun n => (hY n).aemeasurable)
  obtain ⟨t, ht, hp⟩ := gvecProbability_nonzero_frequency (P.map y)
  let c := ‖charFun (P.map y) t‖ / 2
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hn := (hd.tendsto_charFun t).norm
  have he : ∀ᶠ n in atTop, c < ‖charFun (P.map (Y n)) t‖ :=
    hn.eventually (lt_mem_nhds (by change ‖charFun (P.map y) t‖ / 2 < ‖charFun (P.map y) t‖; linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let B := -2 * Real.log c / t^2
  have hB (n : ℕ) (hn : N ≤ n) : Var[Y n; P] ≤ B := by
    have he := hN n hn
    rw [gvecProbability_charFun_norm (hY n) t] at he
    have hl := Real.log_le_log hcpos he.le
    rw [Real.log_exp] at hl
    dsimp [B]
    apply (le_div_iff₀ (sq_pos_of_ne_zero ht)).mpr
    nlinarith
  refine ⟨max B (∑ i ∈ Finset.range N, Var[Y i; P]), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hB n hn).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact Finset.single_le_sum (fun i _ => variance_nonneg (Y i) P)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))

end ProSto.Gaussian
