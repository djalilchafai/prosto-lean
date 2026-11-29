import ProSto.Martingales.DoobMaximalSourceSupremum

/-!
# Source bounded/dominated Lᵖ equivalence for Doob's theorem

Source: `ch-martingales.tex:doobmaxineq`, lines 1513–1520. Both positive
submartingales and martingales are covered. The source supremum retains
infinity on unbounded paths. Its real representation is used only together
with AE finiteness, so totalization of a real supremum cannot make an
unbounded family appear dominated in Lᵖ.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Direct consequence of the two norm bounds: bounded coordinate Lᵖ norms
iff the extended positive supremum belongs to Lᵖ. -/
theorem doobSource_positive_bounded_iff_supremum_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (p : ℝ) (hp : 1 < p) :
    (∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
      MemLp (doobSourceSupremum X) (ENNReal.ofReal p) μ := by
  obtain ⟨hLower, hUpper⟩ := doobSource_infinite_norm_bounds μ ℱ X hX hNonneg p hp
  constructor
  · rintro ⟨C, hC⟩
    have hSup : (⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ) ≤ C := iSup_le hC
    exact lt_of_le_of_lt (hUpper.trans (mul_le_mul_of_nonneg_left hSup (by positivity)))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  · intro hMem
    refine ⟨(eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal hMem.ne]
    exact (le_iSup_of_le n le_rfl).trans hLower

/-- Original process alternatives derive the positive submartingale |X|. -/
theorem doobSource_absolute_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hCase : Martingale X ℱ μ ∨ (Submartingale X ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] X n)) :
    Submartingale (fun n ω => |X n ω|) ℱ μ := by
  rcases hCase with hMart | ⟨hSub, hPos⟩
  · exact abs_of_martingale_is_submartingale μ ℱ X hMart (fun n => (hMart.integrable n).abs)
  · apply hSub.congr
    · intro n
      simpa only [Real.norm_eq_abs] using (hSub.stronglyAdapted n).norm
    · intro n
      exact (hPos n).mono fun ω h => (abs_of_nonneg h).symm

/-- The source last clause from only the original process alternatives. -/
theorem doobSource_bounded_iff_absolute_supremum_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hCase : Martingale X ℱ μ ∨ (Submartingale X ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] X n))
    (p : ℝ) (hp : 1 < p) :
    (∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
      MemLp (doobSourceSupremum (fun n ω => |X n ω|)) (ENNReal.ofReal p) μ := by
  have h := doobSource_positive_bounded_iff_supremum_memLp μ ℱ
    (fun n ω => |X n ω|) (doobSource_absolute_submartingale μ ℱ X hCase)
    (fun n => Filter.Eventually.of_forall fun ω => abs_nonneg _) p hp
  have hMeas (n : ℕ) : AEStronglyMeasurable (X n) μ := by
    rcases hCase with hMart | ⟨hSub, _hPos⟩
    · exact (hMart.integrable n).aestronglyMeasurable
    · exact (hSub.integrable n).aestronglyMeasurable
  have hNormEq (n : ℕ) : eLpNorm (fun ω => |X n ω|) (ENNReal.ofReal p) μ =
      eLpNorm (X n) (ENNReal.ofReal p) μ := by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (X n) (hMeas n)
  simpa only [hNormEq] using h

/-- Lᵖ of an extended nonnegative measurable variable is equivalent to AE
finiteness plus Lᵖ of its real representative, for p>0. -/
theorem doobSource_extended_memLp_iff_real
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (E : Ω → ℝ≥0∞) (hE : Measurable E) (p : ℝ) (hp : 0 < p) :
    MemLp E (ENNReal.ofReal p) μ ↔
      (∀ᵐ ω ∂μ, E ω < ∞) ∧ MemLp (fun ω => (E ω).toReal) (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hRealMeas : AEStronglyMeasurable (fun ω => (E ω).toReal) μ :=
    (ENNReal.measurable_toReal.comp hE).aestronglyMeasurable
  constructor
  · intro hMem
    have hMoment := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hMem
    have hMoment' : (∫⁻ ω, E ω ^ p ∂μ) ≠ ∞ := by
      simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp.le] using hMoment.ne
    have hFinitePow := ae_lt_top (hE.pow_const p) hMoment'
    have hFinite : ∀ᵐ ω ∂μ, E ω < ∞ :=
      hFinitePow.mono fun ω h => (ENNReal.rpow_lt_top_iff_of_pos hp).mp h
    refine ⟨hFinite, hMem.mono'_enorm hRealMeas ?_⟩
    filter_upwards with ω
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · rintro ⟨hFinite, hMem⟩
    apply hMem.of_le_enorm hE.aestronglyMeasurable
    filter_upwards [hFinite] with ω hω
    rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω.ne]

/-- Exact real representation of the absolute supremum. The finiteness
clause in the subsequent equivalence guards its use on unbounded paths. -/
theorem doobSource_absolute_supremum_toReal
    {Ω : Type*} (X : ℕ → Ω → ℝ) :
    (fun ω => (doobSourceSupremum (fun n ω => |X n ω|) ω).toReal) =
      (fun ω => ⨆ n, |X n ω|) := by
  funext ω
  rw [doobSourceSupremum, ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The source bounded/dominated equivalence with a literal real supremum,
and explicit AE finiteness preventing a totalized-supremum loophole. -/
theorem doobSource_bounded_iff_real_absolute_supremum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hCase : Martingale X ℱ μ ∨ (Submartingale X ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] X n))
    (p : ℝ) (hp : 1 < p) :
    (∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
      (∀ᵐ ω ∂μ, doobSourceSupremum (fun n ω => |X n ω|) ω < ∞) ∧
      MemLp (fun ω => ⨆ n, |X n ω|) (ENNReal.ofReal p) μ := by
  rw [doobSource_bounded_iff_absolute_supremum_memLp μ ℱ X hCase p hp]
  have hAbs := doobSource_absolute_submartingale μ ℱ X hCase
  have hMeas : Measurable (doobSourceSupremum (fun n ω => |X n ω|)) :=
    Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
      (((hAbs.stronglyAdapted n).mono (ℱ.le n)).measurable)
  rw [doobSource_extended_memLp_iff_real μ _ hMeas p (by linarith), doobSource_absolute_supremum_toReal]

end ProSto.Martingales
