import ProSto.Martingales.DoobBracketMonotoneConvergence

/-!
# The (L^2)-boundedness criterion for the infinite Doob bracket

Source: `ch-martingales.tex`, theorem `doobdecomp` (iii), immediately after
the monotone-convergence identity at lines 1478–1481. The source concludes
that the martingale is bounded in (L^2) exactly when its infinite oblique
bracket belongs to (L^1).

This module spells out the ENNReal-to-real meaning of (L^1) for the extended
bracket: it must be finite almost surely and its `toReal` representative must
be integrable. The proof uses the integrated bracket identity already
formalized in `DoobBracketMonotoneConvergence`.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

/-- An ENNReal-valued random variable is in `L¹` when it is finite almost
everywhere and its real-valued `toReal` representative is integrable. -/
def ENNRealMemL1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) : Prop :=
  (∀ᵐ ω ∂μ, f ω ≠ ∞) ∧ Integrable (fun ω => (f ω).toReal) μ

/-- On a probability space, the ENNReal `L¹` contract is equivalent to finite
Lebesgue integral. -/
theorem ennrealMemL1_iff_lintegral_lt_top
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ENNRealMemL1 μ f ↔ (∫⁻ ω, f ω ∂μ) < ∞ := by
  constructor
  · rintro ⟨hfinite, hint⟩
    have hiff := (integrable_toReal_iff hf.aemeasurable hfinite).mp hint
    exact lt_top_iff_ne_top.mpr hiff
  · intro hInt
    have hne : (∫⁻ ω, f ω ∂μ) ≠ ∞ := ne_of_lt hInt
    have hfinite : ∀ᵐ ω ∂μ, f ω ≠ ∞ := by
      filter_upwards [ae_lt_top hf hne] with ω hω
      exact hω.ne
    exact ⟨hfinite, integrable_toReal_of_lintegral_ne_top hf.aemeasurable hne⟩

/-- The source meaning of a martingale bounded in (L^2): a common real upper
bound for all its second moments. -/
def UniformSecondMomentBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (M : ℕ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C

private theorem ennrealSubFinite_iff_leftFinite {a b : ℝ≥0∞}
    (hba : b ≤ a) (hb : b < ∞) : a - b < ∞ ↔ a < ∞ := by
  constructor
  · intro hsub
    have hadd : (a - b) + b < ∞ := ENNReal.add_lt_top.mpr ⟨hsub, hb⟩
    rw [tsub_add_cancel_of_le hba] at hadd
    exact hadd
  · intro ha
    exact lt_of_le_of_lt tsub_le_self ha

/-- A finite supremum of ENNReal second moments is equivalent to a uniform
real second-moment bound. The `MemLp` hypotheses make every individual
second moment finite and identify it with its ENNReal integral. -/
theorem secondMomentSup_lt_top_iff_uniformBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞ ↔
      UniformSecondMomentBound μ M := by
  have hMoment (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ =
        ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂μ) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq
      (ae_of_all μ fun ω => sq_nonneg (M n ω))
  rw [iSup_lt_iff]
  constructor
  · rintro ⟨b, hbtop, hb⟩
    refine ⟨b.toReal, fun n => ?_⟩
    have hn : ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂μ) ≤ b := by
      rw [← hMoment n]
      exact hb n
    have hbEq : b = ENNReal.ofReal b.toReal := by
      rw [ENNReal.ofReal_toReal hbtop.ne]
    rw [hbEq] at hn
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hn
  · rintro ⟨C, hC⟩
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun n => ?_⟩
    rw [hMoment n]
    exact ENNReal.ofReal_le_ofReal (hC n)

/-- The corollary after the source monotone-convergence identity:
the martingale is bounded in (L^2) exactly when its infinite bracket is
integrable. This is stated through the explicit ENNReal `L¹` contract above. -/
theorem martingaleL2Bounded_iff_obliqueBracketInfinity_memL1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    UniformSecondMomentBound μ M ↔
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M) := by
  have hBracketMeas : Measurable (obliqueBracketInfinity (μ := μ) ℱ M) :=
    Measurable.iSup fun n =>
      ENNReal.measurable_ofReal.comp (measurable_obliqueBracket ℱ M n)
  rw [ennrealMemL1_iff_lintegral_lt_top hBracketMeas,
    lintegral_obliqueBracketInfinity_eq_sup_moment_sub_initial ℱ M hM hL2]
  let A : ℝ≥0∞ := ⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ
  let b : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ
  have hbase : b ≤ A := by
    exact le_iSup_of_le 0 le_rfl
  have hb : b < ∞ := by
    dsimp [b]
    rw [← ofReal_integral_eq_lintegral_ofReal (hL2 0).integrable_sq
      (ae_of_all μ fun ω => sq_nonneg (M 0 ω))]
    exact ENNReal.ofReal_lt_top
  change UniformSecondMomentBound μ M ↔ A - b < ∞
  rw [ennrealSubFinite_iff_leftFinite hbase hb]
  exact (secondMomentSup_lt_top_iff_uniformBound M hL2).symm

end ProSto.Martingales
