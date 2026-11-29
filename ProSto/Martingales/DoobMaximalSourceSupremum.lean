import ProSto.Martingales.DoobMaximalSourceFinite

/-!
# Exact supremum and infinite horizons in the source Doob theorem

Source: `ch-martingales.tex:doobmaxineq`, lines 1504–1520 and 1554–1600.
The source supremum is kept extended, so an unbounded path retains infinity.
Finite-prefix maxima have exactly the same extended supremum as the original
coordinates. The existing source Doob/MCT bound is transferred to that exact
supremum; taking pth roots also supplies the sharp norm inequalities.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The exact extended nonnegative source supremum. -/
noncomputable def doobSourceSupremum {Ω : Type*} (X : ℕ → Ω → ℝ) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ n, ENNReal.ofReal (X n ω)

/-- Finite running maxima and coordinates define the same extended supremum,
including unbounded paths. -/
theorem doobSource_maximal_eq_coordinate_sup
    {Ω : Type*} (X : ℕ → Ω → ℝ) : doobMaximalProcessENN X = doobSourceSupremum X := by
  funext ω
  have hFinite (n : ℕ) : ENNReal.ofReal (doobFiniteMaximum X n ω) ≤ doobSourceSupremum X ω := by
    induction n with
    | zero => exact le_iSup_of_le 0 le_rfl
    | succ n ih =>
        rw [doobFiniteMaximum, ENNReal.ofReal_max]
        exact max_le ih (le_iSup_of_le (n + 1) le_rfl)
  apply le_antisymm
  · apply iSup_le
    intro n
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact max_le bot_le (hFinite n)
  · apply iSup_le
    intro n
    exact (ENNReal.ofReal_le_ofReal ((doobSource_coordinate_le_maximum X ω n n le_rfl).trans
      (le_max_right 0 _))).trans (le_iSup_of_le n le_rfl)

/-- The extended pth power of the exact supremum is the supremum of the
finite-prefix pth moments, exactly as used in source MCT. -/
theorem doobSource_supremum_rpow_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 < p) (ω : Ω) :
    doobSourceSupremum X ω ^ p =
      ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω) ^ p) := by
  rw [← doobSource_maximal_eq_coordinate_sup X]
  change (⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω))) ^ p = _
  calc
    _ = ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω)) ^ p :=
      (ENNReal.orderIsoRpow p hp).map_iSup _
    _ = _ := by
      apply iSup_congr
      intro n
      exact ENNReal.ofReal_rpow_of_nonneg (le_max_left 0 _) hp.le

/-- Both infinite-horizon moment bounds of the source, without an assumed
finite moment or uniform bound. Infinite values retain their meaning. -/
theorem doobSource_infinite_moment_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (p : ℝ) (hp : 1 < p) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
        ∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ ∧
    (∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  have h := doob_maximal_infinite_rpow_bounds μ ℱ X hX hNonneg p hp
  have hEq : (∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ) =
      ∫⁻ ω, ⨆ n, ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω) ^ p) ∂μ := by
    exact lintegral_congr (doobSource_supremum_rpow_eq X p (by linarith))
  rw [hEq]
  exact h

/-- Taking roots of the source moment inequality preserves its sharp
constant, also when a moment is infinite. -/
theorem doobSource_root_bound (A B : ℝ≥0∞) (p : ℝ) (hp : 1 < p)
    (h : A ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * B) :
    A ^ (1 / p) ≤ ENNReal.ofReal (p / (p - 1)) * B ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ p / (p - 1) := by positivity
  have hRoot := ENNReal.rpow_le_rpow h (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity)] at hRoot
  have hK : ENNReal.ofReal ((p / (p - 1)) ^ p) ^ (1 / p) =
      ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hq hp0.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  simpa only [hK] using hRoot

/-- Positive real functions have the source pth moment root as Lᵖ norm. -/
theorem doobSource_norm_eq_moment_root
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hPos : 0 ≤ᵐ[μ] f)
    (p : ℝ) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hPos] with ω hω
  rw [← ofReal_norm, Real.norm_of_nonneg hω, ENNReal.ofReal_rpow_of_nonneg hω hp.le]

/-- Sharp finite-horizon norm bound, with no assumed coordinate MemLp. -/
theorem doobSource_finite_norm_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (n : ℕ) (p : ℝ) (hp : 1 < p) :
    eLpNorm (doobFiniteMaximum X n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X n) (ENNReal.ofReal p) μ := by
  have hMeas (n : ℕ) : Measurable (doobFiniteMaximum X n) := by
    induction n with
    | zero => exact ((hX.stronglyAdapted 0).mono (ℱ.le 0)).measurable
    | succ n ih => exact ih.max (((hX.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1))).measurable)
  have hMaxNonneg : 0 ≤ᵐ[μ] doobFiniteMaximum X n :=
    (hNonneg 0).mono fun ω h => h.trans (doobSource_coordinate_le_maximum X ω 0 n (Nat.zero_le n))
  rw [doobSource_norm_eq_moment_root μ _ (hMeas n).aestronglyMeasurable hMaxNonneg p (by linarith),
    doobSource_norm_eq_moment_root μ _ (hX.integrable n).aestronglyMeasurable (hNonneg n) p (by linarith)]
  exact doobSource_root_bound _ _ p hp (doobSource_finite_moment_bounds μ ℱ X hX hNonneg n p hp).2

/-- The source infinite moment comparison also yields both sharp norm
bounds, with an extended supremum and no moment-finiteness premise. -/
theorem doobSource_infinite_norm_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (p : ℝ) (hp : 1 < p) :
    (⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ) ≤
        eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ ∧
    eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * ⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hMeas : Measurable (doobSourceSupremum X) :=
    Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
      (((hX.stronglyAdapted n).mono (ℱ.le n)).measurable)
  have hNorm : eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ =
      (∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hMeas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
  have hSupRoot : (⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ^ (1 / p) =
      ⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ := by
    calc
      _ = ⨆ n, (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ^ (1 / p) :=
        (ENNReal.orderIsoRpow (1 / p) (by positivity)).map_iSup _
      _ = _ := by
        apply iSup_congr
        intro n
        exact (doobSource_norm_eq_moment_root μ _ (hX.integrable n).aestronglyMeasurable
          (hNonneg n) p hp0).symm
  obtain ⟨hLower, hUpper⟩ := doobSource_infinite_moment_bounds μ ℱ X hX hNonneg p hp
  rw [hNorm]
  constructor
  · rw [← hSupRoot]
    exact ENNReal.rpow_le_rpow hLower (by positivity)
  · simpa only [hSupRoot] using doobSource_root_bound _ _ p hp hUpper

end ProSto.Martingales
