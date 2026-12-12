import ProSto.Martingales.MartingaleCltConditionalTails
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Active `tlcm-trunc` (a): the localization is the actual predictable
variance-prefix gate. Its conditional variance and mean are derived by
pulling an actual stopped-past indicator through conditional expectation. -/
open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)

def martingaleCltLocalizationEvent (C : ℝ) (k : ℕ) : Set Ω :=
  {ω | martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1) ≤ C}

def martingaleCltLocalizedIncrement (C : ℝ) (k : ℕ) : Ω → ℝ :=
  (martingaleCltLocalizationEvent P ℱ X C k).indicator (X k)

theorem martingaleCltLocalizationEvent_predictable (C : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (martingaleCltLocalizationEvent P ℱ X C k) := by
  have hm : StronglyMeasurable[ℱ k] (fun ω => martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1)) := by
    have hs : StronglyMeasurable[ℱ k] (∑ j ∈ Finset.range (k+1),
        martingaleCltConditionalVariance P ℱ X j) := by
      apply Finset.stronglyMeasurable_sum
      intro j hj
      exact stronglyMeasurable_condExp.mono (ℱ.mono (by have := Finset.mem_range.mp hj; omega))
    have he : (fun ω => martingaleCltPrefix
        (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1)) =
        ∑ j ∈ Finset.range (k+1), martingaleCltConditionalVariance P ℱ X j := by
      funext ω
      simp only [martingaleCltPrefix,Finset.sum_apply]
    rw [he]
    exact hs
  exact measurableSet_le hm.measurable measurable_const

theorem martingaleCltLocalizedIncrement_memLp (C : ℝ) (k : ℕ)
    (hX2 : MemLp (X k) 2 P) : MemLp (martingaleCltLocalizedIncrement P ℱ X C k) 2 P :=
  hX2.indicator ((ℱ.le k) _ (martingaleCltLocalizationEvent_predictable P ℱ X C k)).nullMeasurableSet

theorem martingaleCltLocalizedIncrement_measurable (C : ℝ) (k : ℕ)
    (hXm : Measurable (X k)) : Measurable (martingaleCltLocalizedIncrement P ℱ X C k) :=
  hXm.indicator ((ℱ.le k) _ (martingaleCltLocalizationEvent_predictable P ℱ X C k))

theorem martingaleCltLocalizedIncrement_stronglyMeasurable (C : ℝ) (k : ℕ)
    (hXm : StronglyMeasurable[ℱ (k+1)] (X k)) :
    StronglyMeasurable[ℱ (k+1)] (martingaleCltLocalizedIncrement P ℱ X C k) :=
  hXm.indicator ((ℱ.mono (by omega : k ≤ k+1)) _
    (martingaleCltLocalizationEvent_predictable P ℱ X C k))

theorem martingaleCltLocalizedIncrement_mean_zero (C : ℝ) (k : ℕ)
    (hXi : Integrable (X k) P) (hzero : P[X k | ℱ k] =ᵐ[P] 0) :
    P[martingaleCltLocalizedIncrement P ℱ X C k | ℱ k] =ᵐ[P] 0 := by
  have hi := condExp_indicator hXi (martingaleCltLocalizationEvent_predictable P ℱ X C k)
  filter_upwards [hi,hzero] with ω hiω hzω
  change P[(martingaleCltLocalizationEvent P ℱ X C k).indicator (X k) | ℱ k] ω = 0
  rw [hiω]
  by_cases hω : ω ∈ martingaleCltLocalizationEvent P ℱ X C k
  · simp [hω,hzω]
  · simp [hω]

/-- Actual conditional variance of the localized original increment. -/
theorem martingaleCltLocalizedIncrement_variance (C : ℝ) (k : ℕ)
    (hX2 : MemLp (X k) 2 P) :
    martingaleCltConditionalVariance P ℱ (martingaleCltLocalizedIncrement P ℱ X C) k =ᵐ[P]
      (martingaleCltLocalizationEvent P ℱ X C k).indicator
        (martingaleCltConditionalVariance P ℱ X k) := by
  have he : (fun ω => (martingaleCltLocalizedIncrement P ℱ X C k ω)^2) =
      (martingaleCltLocalizationEvent P ℱ X C k).indicator (fun ω => (X k ω)^2) := by
    funext ω
    by_cases hω : ω ∈ martingaleCltLocalizationEvent P ℱ X C k <;>
      simp [martingaleCltLocalizedIncrement,Set.indicator,hω]
  unfold martingaleCltConditionalVariance
  rw [he]
  exact condExp_indicator hX2.integrable_sq (martingaleCltLocalizationEvent_predictable P ℱ X C k)

theorem martingaleCltLocalizedIncrement_sum_agrees (C : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ≤ C →
      martingaleCltPrefix (fun k => martingaleCltLocalizedIncrement P ℱ X C k ω) n =
        martingaleCltPrefix (fun k => X k ω) n := by
  have hv := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  filter_upwards [hv] with ω hvω hV
  exact martingaleCltLocalized_sum_eq_on_no_overflow _ _ hvω C n hV

/-- The original source's uniform variance bound for the actual localized
increments. Equality with the predictable gated original variance is derived. -/
theorem martingaleCltLocalizedIncrement_total_variance_bound (C : ℝ) (hC : 0 ≤ C)
    (hX2 : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ (martingaleCltLocalizedIncrement P ℱ X C) k ω) n ∧
      martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ (martingaleCltLocalizedIncrement P ℱ X C) k ω) n ≤ C := by
  have hv := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  have he := ae_all_iff.mpr (fun k => martingaleCltLocalizedIncrement_variance P ℱ X C k (hX2 k))
  filter_upwards [hv,he] with ω hvω heω
  have hsum : martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ (martingaleCltLocalizedIncrement P ℱ X C) k ω) n =
      martingaleCltPrefix (martingaleCltLocalized
        (fun k => martingaleCltConditionalVariance P ℱ X k ω)
        (fun k => martingaleCltConditionalVariance P ℱ X k ω) C) n := by
    apply Finset.sum_congr rfl
    intro k _
    exact heω k
  rw [hsum]
  exact ⟨Finset.sum_nonneg fun k _ => martingaleCltLocalized_variance_nonneg _ hvω C k,
    martingaleCltLocalized_prefix_le _ hvω C hC n⟩

/-- The source localization does not increase any actual conditional
Lindeberg tail, including on the gate's null fibers. -/
theorem martingaleCltLocalizedIncrement_tail (C δ : ℝ) (k : ℕ)
    (hXm : Measurable (X k)) (hX2 : MemLp (X k) 2 P) :
    martingaleCltConditionalTail P ℱ (martingaleCltLocalizedIncrement P ℱ X C) δ k =ᵐ[P]
      (martingaleCltLocalizationEvent P ℱ X C k).indicator
        (martingaleCltConditionalTail P ℱ X δ k) := by
  have he : (fun ω => martingaleCltTailSquare δ (martingaleCltLocalizedIncrement P ℱ X C k ω)) =
      (martingaleCltLocalizationEvent P ℱ X C k).indicator
        (fun ω => martingaleCltTailSquare δ (X k ω)) := by
    funext ω
    by_cases hω : ω ∈ martingaleCltLocalizationEvent P ℱ X C k <;>
      simp [martingaleCltLocalizedIncrement,Set.indicator,hω,martingaleCltTailSquare]
  unfold martingaleCltConditionalTail
  rw [he]
  exact condExp_indicator (martingaleCltTailSquare_integrable P _ hXm hX2 δ)
    (martingaleCltLocalizationEvent_predictable P ℱ X C k)

theorem martingaleCltLocalizedIncrement_total_tail_le (C δ : ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    (fun ω => martingaleCltPrefix
      (fun k => martingaleCltConditionalTail P ℱ (martingaleCltLocalizedIncrement P ℱ X C) δ k ω) n) ≤ᵐ[P]
    (fun ω => martingaleCltPrefix (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n) := by
  have hn := ae_all_iff.mpr (martingaleCltConditionalTail_nonneg P ℱ X δ)
  have he := ae_all_iff.mpr (fun k => martingaleCltLocalizedIncrement_tail P ℱ X C δ k (hXm k) (hX2 k))
  filter_upwards [hn,he] with ω hnω heω
  apply Finset.sum_le_sum
  intro k _
  rw [heω k]
  by_cases hω : ω ∈ martingaleCltLocalizationEvent P ℱ X C k
  · simp [hω]
  · simpa [hω] using hnω k

theorem martingaleCltLocalizedIncrement_total_variance_agrees (C : ℝ)
    (hX2 : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ X k ω) n ≤ C →
      martingaleCltPrefix
        (fun k => martingaleCltConditionalVariance P ℱ (martingaleCltLocalizedIncrement P ℱ X C) k ω) n =
      martingaleCltPrefix (fun k => martingaleCltConditionalVariance P ℱ X k ω) n := by
  have hv := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  have he := ae_all_iff.mpr (fun k => martingaleCltLocalizedIncrement_variance P ℱ X C k (hX2 k))
  filter_upwards [hv,he] with ω hvω heω hV
  calc
    _ = martingaleCltPrefix (martingaleCltLocalized
      (fun k => martingaleCltConditionalVariance P ℱ X k ω)
      (fun k => martingaleCltConditionalVariance P ℱ X k ω) C) n := by
        apply Finset.sum_congr rfl
        intro k _
        exact heω k
    _ = _ := martingaleCltLocalized_sum_eq_on_no_overflow _ _ hvω C n hV

end ProSto.Martingales
