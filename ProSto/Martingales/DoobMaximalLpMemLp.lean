import ProSto.Martingales.DoobMaximalLpEquivalence
import ProSto.Martingales.AbsoluteValueSubmartingale

/-!
# `MemLp` formulation of Doob's maximal criterion

Source: the last consequence of `doobmaxineq` (ii), `ch-martingales.tex`,
lines 1515–1520. The maximal process is kept in `ℝ≥0∞`, so paths on which
the supremum is infinite retain that value instead of being assigned a real
default. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

noncomputable section

/-- Extended nonnegative running maximum, as the supremum of the finite
running maxima. -/
def doobMaximalProcessENN {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω))

private theorem doob_finite_max_enn_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (n : ℕ) :
    Measurable (fun ω => ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω))) := by
  have hmax : Measurable (doobFiniteMaximum X n) := by
    induction n with
    | zero => exact (hX 0).mono (ℱ.le 0) |>.measurable
    | succ n ih => exact ih.max ((hX (n + 1)).mono (ℱ.le (n + 1)) |>.measurable)
  exact ENNReal.measurable_ofReal.comp (measurable_const.max hmax)

/-- The extended running maximum is measurable for an adapted process. -/
theorem measurable_doobMaximalProcessENN
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) :
    Measurable (doobMaximalProcessENN X) := by
  exact Measurable.iSup fun n => doob_finite_max_enn_measurable ℱ X hX n

private theorem doob_finite_maximum_mono_path
    {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (doobFiniteMaximum X · ω) := by
  intro m n hmn
  induction n with
  | zero => have : m = 0 := Nat.le_zero.mp hmn; subst m; rfl
  | succ n ih =>
      by_cases hm : m ≤ n
      · exact (ih hm).trans (le_max_left _ _)
      · have : m = n + 1 := by omega
        subst m
        simp [doobFiniteMaximum]

private theorem doob_maximal_processENN_rpow_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (p : ℝ) (hp : 0 < p) :
    doobMaximalProcessENN X ω ^ p =
      ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω) ^ p) := by
  let f : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω))
  have hf : Monotone f := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    exact max_le_max le_rfl (doob_finite_maximum_mono_path X ω hmn)
  have hfp : Monotone (fun n => f n ^ p) := fun m n h =>
    ENNReal.rpow_le_rpow (hf h) hp.le
  have hcontinuous : Filter.Tendsto (fun n => f n ^ p) Filter.atTop
      (nhds ((⨆ n, f n) ^ p)) := by
    exact (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp
      (tendsto_atTop_iSup hf)
  have hsup : Filter.Tendsto (fun n => f n ^ p) Filter.atTop
      (nhds (⨆ n, f n ^ p)) := tendsto_atTop_iSup hfp
  have hpow : (⨆ n, f n) ^ p = ⨆ n, f n ^ p :=
    tendsto_nhds_unique hcontinuous hsup
  rw [doobMaximalProcessENN, hpow]
  apply iSup_congr
  intro n
  dsimp [f]
  rw [ENNReal.ofReal_rpow_of_nonneg (le_max_left 0 _) hp.le]

/-- The `MemLp` property of the extended running maximum is exactly the
finiteness of its extended `p`th moment. The moment is the monotone limit of
the finite-maximum moments used in the preceding Doob proof. -/
theorem memLp_doobMaximalProcessENN_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X)
    (p : ℝ) (hp : 1 < p) :
    MemLp (doobMaximalProcessENN X) (ENNReal.ofReal p) μ ↔
      doobRunningSupMomentENN μ X p < ∞ := by
  have hp0 : 0 < p := by linarith
  have hpenn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpennTop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas := measurable_doobMaximalProcessENN ℱ X hX
  have hmoment :
      (∫⁻ ω, ‖doobMaximalProcessENN X ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ) =
        doobRunningSupMomentENN μ X p := by
    rw [ENNReal.toReal_ofReal hp0.le]
    unfold doobRunningSupMomentENN
    apply lintegral_congr_ae
    filter_upwards with ω
    rw [enorm_eq_self, doob_maximal_processENN_rpow_eq X ω p hp0]
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpenn0 hpennTop hmeas.aestronglyMeasurable,
    hmoment]
  have hpInv : 0 < 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact one_div_pos.mpr hp0
  exact ENNReal.rpow_lt_top_iff_of_pos hpInv

/-- The source's bounded-in-`Lᵖ` criterion, phrased as uniform finiteness of
terminal `p`th moments, is equivalent to `MemLp` of the extended running
maximum. -/
theorem doob_terminal_moments_finite_iff_memLp_maximum
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) :
    doobTerminalMomentsSupENN μ X p < ∞ ↔
      MemLp (doobMaximalProcessENN X) (ENNReal.ofReal p) μ := by
  rw [doob_bounded_iff_running_sup_inLp μ ℱ X hX hXnonneg p hp]
  exact (memLp_doobMaximalProcessENN_iff μ ℱ X hX.1 p hp).symm

/-- Uniform finiteness of the terminal moments implies that every terminal
coordinate belongs to `Lᵖ`. This makes the usual norm-based meaning of
“bounded in `Lᵖ`” explicit on the source side. -/
theorem doob_terminal_coordinates_memLp_of_moment_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X)
    (hXnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (p : ℝ) (hp : 1 < p)
    (hMomentSup : doobTerminalMomentsSupENN μ X p < ∞) :
    ∀ n, MemLp (X n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hpenn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpennTop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  intro n
  have hnonneg : 0 ≤ᵐ[μ] fun ω => X n ω ^ p := by
    filter_upwards [hXnonneg n] with ω hω
    exact Real.rpow_nonneg hω p
  have hpowMeas : AEStronglyMeasurable (fun ω => X n ω ^ p) μ :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      ((hX n).mono (ℱ.le n) |>.measurable)).aestronglyMeasurable
  have hmomentLe :
      (∫⁻ ω, ENNReal.ofReal (max 0 (X n ω) ^ p) ∂μ) ≤
        doobTerminalMomentsSupENN μ X p := le_iSup_of_le n le_rfl
  have hfinite : (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hMomentSup
    calc
      (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
          ∫⁻ ω, ENNReal.ofReal (max 0 (X n ω) ^ p) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hXnonneg n] with ω hω
        have hmax : max 0 (X n ω) = X n ω := max_eq_right hω
        rw [hmax]
      _ ≤ doobTerminalMomentsSupENN μ X p := hmomentLe
  have hpowInt : Integrable (fun ω => X n ω ^ p) μ := by
    exact ⟨hpowMeas, (hasFiniteIntegral_iff_ofReal hnonneg).2 hfinite⟩
  have hnormInt : Integrable (fun ω => ‖X n ω‖ ^ p) μ := by
    apply hpowInt.congr
    filter_upwards [hXnonneg n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
  apply (integrable_norm_rpow_iff ((hX n).mono (ℱ.le n) |>.aestronglyMeasurable)
    hpenn0 hpennTop).mp
  simpa [ENNReal.toReal_ofReal hp0.le] using hnormInt

/-- Martingale case of the final source criterion. The course obtains it by
applying the positive-submartingale result to `|M|`; integrability of each
coordinate is explicit because Mathlib's `Martingale` structure does not
include it in its proposition. -/
theorem martingale_terminal_moments_finite_iff_memLp_abs_maximum
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hMint : ∀ n, Integrable (M n) μ)
    (p : ℝ) (hp : 1 < p) :
    doobTerminalMomentsSupENN μ (fun n ω => |M n ω|) p < ∞ ↔
      MemLp (doobMaximalProcessENN (fun n ω => |M n ω|))
        (ENNReal.ofReal p) μ := by
  have habsInt : ∀ n, Integrable (fun ω => |M n ω|) μ := by
    intro n
    simpa [Real.norm_eq_abs] using (hMint n).norm
  have habsSub := abs_of_martingale_is_submartingale μ ℱ M hM habsInt
  have habsNonneg : ∀ n, 0 ≤ᵐ[μ] (fun ω => |M n ω|) := by
    intro n
    filter_upwards with ω
    exact abs_nonneg _
  exact doob_terminal_moments_finite_iff_memLp_maximum μ ℱ
    (fun n ω => |M n ω|) habsSub habsNonneg p hp

end
end ProSto.Martingales
