import ProSto.Martingales.UpcrossingSourcePathwiseGain
import ProSto.Martingales.UpcrossingComplementTransformExpectation

/-!
# Full source Doob upcrossing inequality

Source: `ch-martingales.tex:doobup`, lines 2138–2200. Original submartingale
assumptions give the positive-part submartingale Y. The actual recursive
source intervals give H, K=1−H and their predictability/ranges. Interval
telescoping supplies the pathwise completed-crossing gain. The accepted
predictable-transform theorem gives nonnegative expected complementary gain.
The exact sum H+K=1 telescopes to Y_n−Y_0, retaining the source's initial
positive-part subtraction. No packaged upcrossing inequality is invoked.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- Convex increasing source transformation produces Y=(X−a)⁺. -/
theorem sourceUpcrossing_positivePart_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) (a : ℝ) :
    Submartingale (sourceUpcrossingPositivePart X a) ℱ μ := by
  have hShift := hX.sub_martingale (martingale_const ℱ μ a)
  have hPos := positivePart_of_submartingale_is_submartingale μ ℱ
    (fun k ω => X k ω - a) hShift (fun k => (hShift.integrable k).pos_part)
  change Submartingale (fun k ω => max (X k ω - a) 0) ℱ μ
  exact hPos

/-- The recursive source count is integrable; this follows from its proved
finite-count bridge and derived crossing-time measurability/boundedness. -/
theorem sourceUpcrossingsAt_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    Integrable (fun ω => (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ)) μ := by
  have h := hX.integrable_upcrossingsBefore (μ := μ) (N := n + 1) hab
  simpa only [sourceUpcrossingsAt_eq_bounded_count X hab] using h

/-- The exact source decomposition of the two transform gains. -/
theorem sourceUpcrossing_complementary_gains_sum
    {Ω : Type*} (H Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTransform H Y n ω + discreteTransform (fun k ω => 1 - H k ω) Y n ω = Y n ω - Y 0 ω := by
  rw [sourceUpcrossing_transform_range, sourceUpcrossing_transform_range,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ k ∈ Finset.range n, (Y (k + 1) ω - Y k ω) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := Finset.sum_range_sub (fun k => Y k ω) n

/-- Full original `doobup`: all a<b and all horizons, from only the actual
submartingale premise. The count is the source recursive completion count. -/
theorem doobUpcrossing_full_source_inequality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (a b : ℝ) (hab : a < b) (n : ℕ) :
    (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, (X n ω - a)⁺ - (X 0 ω - a)⁺ ∂μ := by
  let H := sourceUpcrossingHolding X a b n
  let K : ℕ → Ω → ℝ := fun k ω => 1 - H k ω
  let Y := sourceUpcrossingPositivePart X a
  have hY := sourceUpcrossing_positivePart_submartingale μ ℱ X hX a
  have hH := sourceUpcrossingHolding_predictable ℱ X hX.stronglyAdapted a b n
  have hHRange (k : ℕ) (ω : Ω) : 0 ≤ H k ω ∧ H k ω ≤ 1 := sourceUpcrossingHolding_range X a b n k ω
  have hK : IsStronglyPredictable ℱ K := by
    apply IsStronglyPredictable.iff_measurable_add_one.mpr
    refine ⟨?_, ?_⟩
    · simpa [K, H, sourceUpcrossingHolding] using (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω => (1 : ℝ)))
    · intro k
      exact stronglyMeasurable_const.sub (hH.measurable_add_one k)
  have hKRange (k : ℕ) (ω : Ω) : 0 ≤ K k ω ∧ K k ω ≤ 1 := by
    dsimp [K]
    constructor <;> linarith [(hHRange k ω).1, (hHRange k ω).2]
  have hHBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ω, ‖H k ω‖ ≤ C := by
    refine ⟨1, by norm_num, ?_⟩
    intro k ω
    rw [Real.norm_of_nonneg (hHRange k ω).1]
    exact (hHRange k ω).2
  have hKBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ω, ‖K k ω‖ ≤ C := by
    refine ⟨1, by norm_num, ?_⟩
    intro k ω
    rw [Real.norm_of_nonneg (hKRange k ω).1]
    exact (hKRange k ω).2
  have hHSub := (predictableTransform_source_lemma μ ℱ H Y).2.2.2 hH hHBound (fun k ω => (hHRange k ω).1) hY
  have hKSub := (predictableTransform_source_lemma μ ℱ K Y).2.2.2 hK hKBound (fun k ω => (hKRange k ω).1) hY
  have hCountInt := sourceUpcrossingsAt_integrable μ ℱ X hX.stronglyAdapted hab n
  have hGainBound : (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, discreteTransform H Y n ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hCountInt.const_mul _) (hHSub.integrable n)
      (Filter.Eventually.of_forall fun ω => sourceUpcrossing_pathwise_gain X hab n ω)
  have hComplement := predictable_unit_interval_transform_integral_nonneg ℱ K Y hK hKRange hY n
  have hSplit : (∫ ω, discreteTransform H Y n ω ∂μ) + (∫ ω, discreteTransform K Y n ω ∂μ) =
      ∫ ω, Y n ω - Y 0 ω ∂μ := by
    rw [← integral_add (hHSub.integrable n) (hKSub.integrable n)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => sourceUpcrossing_complementary_gains_sum H Y n ω)
  change _ ≤ ∫ ω, Y n ω - Y 0 ω ∂μ
  linarith

end ProSto.Martingales
