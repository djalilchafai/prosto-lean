import ProSto.Martingales.DoobBracketMonotone

/-!
# Monotone convergence of the Doob bracket

Source: `ch-martingales.tex`, theorem `doobdecomp` (iii), proof lines
1478–1481. The source takes the increasing limit of the finite oblique
brackets, uses monotone convergence, and substitutes the finite second-moment
identity. The extended bracket here is the supremum of the finite brackets
after their nonnegative-real embedding in `ENNReal`; the common almost-sure
monotonicity from `DoobBracketMonotone` identifies it as their pathwise limit.
-/

open MeasureTheory
open Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- The infinite oblique bracket, as the `ENNReal` supremum of the finite
brackets. On the common full-measure set where they are nonnegative and
monotone, this is their increasing pathwise limit. -/
noncomputable def obliqueBracketInfinity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (obliqueBracket ℱ μ M n ω)

/-- Each finite bracket is measurable as a finite sum of conditional
expectations. -/
theorem measurable_obliqueBracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) :
    Measurable (obliqueBracket ℱ μ M n) := by
  unfold obliqueBracket
  exact (Finset.stronglyMeasurable_sum (Finset.range n) fun k hk =>
    (stronglyMeasurable_condExp.mono (ℱ.le k))).measurable

/-- The nonnegative extended finite brackets increase to their supremum
almost surely. -/
theorem obliqueBracketENNReal_tendsto_infinity_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) atTop
        (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω)) := by
  filter_upwards [obliqueBracket_increasing_and_nonneg_ae ℱ M] with ω hω
  rcases hω with ⟨hmono, _hnonneg⟩
  have hmonoENN : Monotone (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) := by
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (hmono hij)
  exact tendsto_atTop_iSup hmonoENN

private theorem integrable_obliqueBracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) :
    Integrable (obliqueBracket ℱ μ M n) μ := by
  unfold obliqueBracket
  simpa only [obliqueBracketIncrement] using
    integrable_finsetSum' (Finset.range n) (fun k hk => by
      change Integrable
        (μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k]) μ
      exact integrable_condExp)

/-- For each finite horizon, the ENNReal integral of the bracket is the
second-moment increase from time zero to that horizon. -/
theorem lintegral_ofReal_obliqueBracket_eq_momentIncrease
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
        (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ) := by
  have hBracketNonneg : 0 ≤ᵐ[μ] obliqueBracket ℱ μ M n :=
    obliqueBracket_nonneg_ae ℱ M n
  have hBracketInt := integrable_obliqueBracket (μ := μ) ℱ M n
  have hBracketLInt :=
    ofReal_integral_eq_lintegral_ofReal hBracketInt hBracketNonneg
  have hIdentity := integral_obliqueBracket_eq_secondMoment_sub ℱ M hM hL2 n
  have hZeroMomentNonneg : 0 ≤ ∫ ω, M 0 ω ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg (M 0 ω)
  have hMomentInt (k : ℕ) : Integrable (fun ω => M k ω ^ 2) μ :=
    (hL2 k).integrable_sq
  have hMomentLInt (k : ℕ) :
      ENNReal.ofReal (∫ ω, M k ω ^ 2 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (M k ω ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hMomentInt k)
      (ae_of_all μ fun ω => sq_nonneg (M k ω))
  rw [← hBracketLInt, hIdentity, ENNReal.ofReal_sub _ hZeroMomentNonneg,
    hMomentLInt n, hMomentLInt 0]

/-- Monotone convergence gives the source's infinite-bracket expectation
identity in `ENNReal`. All terms are extended nonnegative integrals, so the
statement includes infinite second moments on the right-hand supremum. -/
theorem lintegral_obliqueBracketInfinity_eq_sup_moment_sub_initial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ) =
      (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
        (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ) := by
  have hMeas (n : ℕ) : Measurable (fun ω =>
      ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_obliqueBracket ℱ M n)
  have hMono : ∀ n, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ≤
        ENNReal.ofReal (obliqueBracket ℱ μ M (n + 1) ω) := by
    intro n
    filter_upwards [obliqueBracket_increasing_and_nonneg_ae ℱ M] with ω hω
    exact ENNReal.ofReal_le_ofReal (hω.1 (by omega))
  calc
    ∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ M ω ∂μ =
        ⨆ n, ∫⁻ ω, ENNReal.ofReal (obliqueBracket ℱ μ M n ω) ∂μ := by
          exact lintegral_iSup_ae hMeas hMono
    _ = ⨆ n, ((∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
          (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ)) := by
          apply iSup_congr
          intro n
          exact lintegral_ofReal_obliqueBracket_eq_momentIncrease ℱ M hM hL2 n
    _ = (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) -
          (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ) := by
          exact ENNReal.iSup_sub.symm

end ProSto.Martingales
