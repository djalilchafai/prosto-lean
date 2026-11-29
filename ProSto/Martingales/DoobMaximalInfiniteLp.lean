import ProSto.Martingales.DoobMaximalFiniteLpFull

/-!
# Infinite-horizon Doob maximal inequality in `Lᵖ`

Source: `ch-martingales.tex`, statement of `doobmaxineq` (ii), lines
1507–1515. The course says to pass from the finite-horizon inequality to the
infinite horizon by monotone convergence. This module performs that passage
for the nonnegative extended integral: it applies the finite theorem at each
`n`, then uses `lintegral_iSup` on the increasing finite maxima. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

noncomputable section

/-- The extended `p`th moment of the running maximum through time `n`.
`max 0` makes the sequence pointwise increasing even outside the almost-sure
set where the course's process is nonnegative. -/
private def doobFiniteMaximumMomentENN
    {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) : Ω → ℝ≥0∞ :=
  fun ω => ENNReal.ofReal (max 0 (doobFiniteMaximum X n ω) ^ p)

private theorem doob_finite_maximum_momentENN_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (p : ℝ) (hp : 1 < p) (n : ℕ) :
    Measurable (doobFiniteMaximumMomentENN X p n) := by
  have hmax : Measurable (doobFiniteMaximum X n) := by
    induction n with
    | zero => exact (hX 0).mono (ℱ.le 0) |>.measurable
    | succ n ih =>
        exact ih.max ((hX (n + 1)).mono (ℱ.le (n + 1)) |>.measurable)
  have hclip : Measurable (fun ω => max 0 (doobFiniteMaximum X n ω)) :=
    measurable_const.max hmax
  have hpow : Measurable (fun ω => max 0 (doobFiniteMaximum X n ω) ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).measurable.comp hclip
  exact ENNReal.measurable_ofReal.comp hpow

/-- The moments of finite running maxima increase pointwise after clipping at
zero; on the course's almost-surely nonnegative event, the clipping is inert. -/
private theorem doob_finite_maximum_momentENN_monotone
    {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ) (hp : 1 < p) :
    Monotone (doobFiniteMaximumMomentENN X p) := by
  intro m n hmn ω
  unfold doobFiniteMaximumMomentENN
  have hmax : doobFiniteMaximum X m ω ≤ doobFiniteMaximum X n ω := by
    induction n with
    | zero =>
        have : m = 0 := Nat.le_zero.mp hmn
        subst m
        rfl
    | succ n ih =>
        by_cases hmn' : m ≤ n
        · exact (ih hmn').trans (le_max_left _ _)
        · have : m = n + 1 := by omega
          subst m
          rfl
  have hclip : max 0 (doobFiniteMaximum X m ω) ≤
      max 0 (doobFiniteMaximum X n ω) := max_le_max le_rfl hmax
  have hleft : 0 ≤ max 0 (doobFiniteMaximum X m ω) := le_max_left _ _
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hleft hclip (by linarith))

private theorem doob_finite_maximum_nonneg_of_path
    {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (hX : ∀ j, 0 ≤ X j ω) (n : ℕ) :
    0 ≤ doobFiniteMaximum X n ω := by
  induction n with
  | zero => simpa [doobFiniteMaximum] using hX 0
  | succ n ih => exact le_max_of_le_left ih

private theorem doob_finite_maximum_ge_last
    {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    X n ω ≤ doobFiniteMaximum X n ω := by
  induction n with
  | zero => rfl
  | succ n ih => exact le_max_right _ _

/-- Infinite-horizon Doob inequality, in the extended-integral form supplied
by monotone convergence. The right side is the supremum of the terminal
moments, so the statement also covers the value `∞`. The finite-moment
assumptions make every finite application of the course's item (ii) valid. -/
theorem doob_maximal_infinite_rpow_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p)
    (hMoment : ∀ n, Integrable (fun ω => X n ω ^ p) μ) :
    ∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ⨆ n, ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hMeas : ∀ n, Measurable (doobFiniteMaximumMomentENN X p n) := by
    intro n
    exact doob_finite_maximum_momentENN_measurable ℱ X hX.1 p hp n
  have hMono : Monotone (doobFiniteMaximumMomentENN X p) :=
    doob_finite_maximum_momentENN_monotone X p hp
  have hFiniteBound (n : ℕ) :
      ∫⁻ ω, doobFiniteMaximumMomentENN X p n ω ∂μ ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) *
          ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ) := by
    let Y : Ω → ℝ := doobFiniteMaximum X n
    have hYint : Integrable (fun ω => Y ω ^ p) μ := by
      have hmem := doob_finite_maximum_memLp μ ℱ X hX hXnonneg p hp n (hMoment n)
      have hnonneg : 0 ≤ᵐ[μ] Y := by
        filter_upwards [ae_all_iff.2 hXnonneg] with ω hω
        exact doob_finite_maximum_nonneg_of_path X ω hω n
      have hnorm := hmem.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      apply hnorm.congr
      filter_upwards [hnonneg] with ω hω
      rw [Real.norm_of_nonneg hω, ENNReal.toReal_ofReal hp0.le]
    have hYnonneg : 0 ≤ᵐ[μ] fun ω => Y ω ^ p := by
      filter_upwards [ae_all_iff.2 hXnonneg] with ω hω
      have hY := doob_finite_maximum_nonneg_of_path X ω hω n
      exact Real.rpow_nonneg hY p
    have hMomentBound := doob_maximal_finite_rpow_bound μ ℱ X hX hXnonneg
      p hp n (hMoment n)
    have hFiniteEq :
        ∫⁻ ω, doobFiniteMaximumMomentENN X p n ω ∂μ =
          ENNReal.ofReal (∫ ω, Y ω ^ p ∂μ) := by
      calc
        ∫⁻ ω, doobFiniteMaximumMomentENN X p n ω ∂μ =
            ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_all_iff.2 hXnonneg] with ω hω
          have hY := doob_finite_maximum_nonneg_of_path X ω hω n
          simp [doobFiniteMaximumMomentENN, Y, hY]
        _ = ENNReal.ofReal (∫ ω, Y ω ^ p ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hYint hYnonneg).symm
    rw [hFiniteEq]
    have hbound := ENNReal.ofReal_le_ofReal hMomentBound
    have hXmoment_nonneg : 0 ≤ ∫ ω, X n ω ^ p ∂μ :=
      integral_nonneg_of_ae (by
        filter_upwards [hXnonneg n] with ω hω
        exact Real.rpow_nonneg hω p)
    calc
      ENNReal.ofReal (∫ ω, Y ω ^ p ∂μ) ≤
          ENNReal.ofReal (((p / (p - 1)) ^ p) * ∫ ω, X n ω ^ p ∂μ) := hbound
      _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
          ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ) := by
        rw [ENNReal.ofReal_mul (by positivity)]
  calc
    ∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ =
        ⨆ n, ∫⁻ ω, doobFiniteMaximumMomentENN X p n ω ∂μ :=
      lintegral_iSup hMeas hMono
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ⨆ n, ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ) := by
      apply iSup_le
      intro n
      exact (hFiniteBound n).trans
        (mul_le_mul_of_nonneg_left (le_iSup_of_le n le_rfl) (by positivity))

/-- Full infinite-horizon bound with the source's extended supremum of
terminal moments. If that supremum is infinite, the inequality is immediate;
if it is finite, it supplies integrability of every terminal `p`th moment,
after which the preceding finite-moment theorem and monotone convergence
apply. -/
theorem doob_maximal_infinite_rpow_bound_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) :
    ∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  let M : ℝ≥0∞ := ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ
  have hp0 : 0 < p := by linarith
  have hC : 0 < (p / (p - 1)) ^ p := Real.rpow_pos_of_pos (by positivity) _
  by_cases hM : M = ∞
  · change (∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * M
    rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · have hMoment (n : ℕ) : Integrable (fun ω => X n ω ^ p) μ := by
      have hpow_nonneg : 0 ≤ᵐ[μ] fun ω => X n ω ^ p := by
        filter_upwards [hXnonneg n] with ω hω
        exact Real.rpow_nonneg hω p
      have hXmeas : Measurable (X n) := (hX.1 n).mono (ℱ.le n) |>.measurable
      have hpow_meas : AEStronglyMeasurable (fun ω => X n ω ^ p) μ :=
        ((Real.continuous_rpow_const hp0.le).measurable.comp hXmeas).aestronglyMeasurable
      have hle : (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤ M :=
        le_iSup_of_le n le_rfl
      have hfinite : (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) < ∞ :=
        lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hM)
      exact ⟨hpow_meas, (hasFiniteIntegral_iff_ofReal hpow_nonneg).2 hfinite⟩
    have hsubcase := doob_maximal_infinite_rpow_bound μ ℱ X hX hXnonneg p hp hMoment
    have hconvert :
        (⨆ n, ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ)) = M := by
      apply iSup_congr
      intro n
      exact ofReal_integral_eq_lintegral_ofReal (hMoment n) (by
        filter_upwards [hXnonneg n] with ω hω
        exact Real.rpow_nonneg hω p)
    calc
      (∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ) ≤
          ENNReal.ofReal ((p / (p - 1)) ^ p) *
            ⨆ n, ENNReal.ofReal (∫ ω, X n ω ^ p ∂μ) := hsubcase
      _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * M := by rw [hconvert]

/-- The lower half of the infinite-horizon moment comparison from the course.
Every terminal value is bounded by the running maximum through that time, and
monotone convergence then compares the suprema of the moments. -/
theorem doob_maximal_infinite_rpow_lower_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) :
    ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ ≤
      ∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ := by
  have hp0 : 0 < p := by linarith
  have hMeas : ∀ n, Measurable (doobFiniteMaximumMomentENN X p n) := by
    intro n
    exact doob_finite_maximum_momentENN_measurable ℱ X hX.1 p hp n
  apply iSup_le
  intro n
  apply lintegral_mono_ae
  filter_upwards [hXnonneg n] with ω hXω
  have hXle : X n ω ≤ max 0 (doobFiniteMaximum X n ω) :=
    (doob_finite_maximum_ge_last X n ω).trans (le_max_right _ _)
  have hpow := Real.rpow_le_rpow hXω hXle hp0.le
  exact (ENNReal.ofReal_le_ofReal hpow).trans (le_iSup_of_le n le_rfl)

/-- The pair of infinite-horizon moment inequalities in `doobmaxineq` (ii).
The maximum is represented as the increasing supremum of the finite running
maximum moments, so the statement remains meaningful when either side is
infinite. -/
theorem doob_maximal_infinite_rpow_bounds
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
      ∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ ∧
    (∫⁻ ω, ⨆ n, doobFiniteMaximumMomentENN X p n ω ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) *
        ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  exact ⟨doob_maximal_infinite_rpow_lower_bound μ ℱ X hX hXnonneg p hp,
    doob_maximal_infinite_rpow_bound_general μ ℱ X hX hXnonneg p hp⟩

end
end ProSto.Martingales
