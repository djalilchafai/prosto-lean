import ProSto.Martingales.LpBoundedSourceMaximalDomination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Dominated convergence in the source Lᵖ martingale proof

Source: `ch-martingales.tex:martborLp`, lines 1980–1999. This general
analytic stage consumes the already constructed Lᵖ maximal dominator. It
applies dominated convergence first to |M_n|^p and then to |M_n-L|^p, using
the source bound 2^(p-1)(S^p+|L|^p). No probabilistic convergence theorem is
used in this stage.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The convex power estimate used in the source error dominator. -/
theorem lpSource_add_rpow_le (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a, ha⟩ : ℝ≥0) (⟨b, hb⟩ : ℝ≥0) hp
  exact_mod_cast h

/-- Both dominated-convergence conclusions of the source proof, under the
derived maximal Lᵖ dominator. -/
theorem lpSource_dominated_moments_and_Lp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, AEStronglyMeasurable (M n) μ)
    (L S : Ω → ℝ) (p : ℝ) (hp : 1 < p)
    (hL : MemLp L (ENNReal.ofReal p) μ) (hS : MemLp S (ENNReal.ofReal p) μ)
    (hSnonneg : ∀ ω, 0 ≤ S ω)
    (hDom : ∀ᵐ ω ∂μ, ∀ n, |M n ω| ≤ S ω)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) :
    Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |L ω| ^ p ∂μ)) ∧
    Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hpenn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hSpow : Integrable (fun ω => S ω ^ p) μ := by
    have h := hS.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hSnonneg _)] using h
  have hLpow : Integrable (fun ω => |L ω| ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hL.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
  have hPowMeas (n : ℕ) : AEStronglyMeasurable (fun ω => |M n ω| ^ p) μ :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hMeas n).norm
  have hMoment := tendsto_integral_of_dominated_convergence (fun ω => S ω ^ p)
    hPowMeas hSpow (fun n => by
      filter_upwards [hDom] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hω n) hp0.le) (by
      filter_upwards [hAE] with ω hω
      exact (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hω.abs)
  let B : Ω → ℝ := fun ω => 2 ^ (p - 1) * (S ω ^ p + |L ω| ^ p)
  have hBInt : Integrable B μ := (hSpow.add hLpow).const_mul _
  have hErrorMeas (n : ℕ) : AEStronglyMeasurable (fun ω => |M n ω - L ω| ^ p) μ := by
    have h := (hMeas n).sub hL.aestronglyMeasurable
    simpa [Real.norm_eq_abs] using
      (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable h.norm
  have hErrorInt (n : ℕ) : Integrable (fun ω => |M n ω - L ω| ^ p) μ := by
    apply hBInt.mono_nonneg (hErrorMeas n)
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    filter_upwards [hDom] with ω hω
    exact (Real.rpow_le_rpow (abs_nonneg _) ((abs_sub (M n ω) (L ω)).trans
      (add_le_add (hω n) (le_refl |L ω|))) hp0.le).trans
        (lpSource_add_rpow_le (S ω) |L ω| p (hSnonneg ω) (abs_nonneg _) hp.le)
  have hError := tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ)) B hErrorMeas hBInt (fun n => by
    filter_upwards [hDom] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (Real.rpow_le_rpow (abs_nonneg _) ((abs_sub (M n ω) (L ω)).trans
      (add_le_add (hω n) (le_refl |L ω|))) hp0.le).trans
        (lpSource_add_rpow_le (S ω) |L ω| p (hSnonneg ω) (abs_nonneg _) hp.le)) (by
      filter_upwards [hAE] with ω hω
      have ht := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
        (hω.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => L ω) atTop (𝓝 (L ω)))).abs
      simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using ht)
  have hErrorZero : Tendsto (fun n => ∫ ω, |M n ω - L ω| ^ p ∂μ) atTop (𝓝 0) := by
    simpa using hError
  have hENN := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hErrorZero
  have hRoot := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hENN
  refine ⟨hMoment, ?_⟩
  have hEq (n : ℕ) : eLpNorm (M n - L) (ENNReal.ofReal p) μ =
      ENNReal.ofReal (∫ ω, |M n ω - L ω| ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpenn ENNReal.ofReal_ne_top
      ((hMeas n).sub hL.aestronglyMeasurable), ENNReal.toReal_ofReal hp0.le]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (hErrorInt n)
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
    apply lintegral_congr
    intro ω
    rw [Pi.sub_apply, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  simp only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at hRoot
  exact hRoot.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)

end ProSto.Martingales
