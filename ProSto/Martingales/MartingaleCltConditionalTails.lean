import ProSto.Martingales.MartingaleCltLocalizationAlgebra
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Martingale.Basic

/-! Active `tlcm-trunc` (b): the small-jump conditional-variance estimate
is derived from actual square-integrable increments and their conditional
tails. No variance/tail estimate is an assumed source premise. -/
open MeasureTheory
open scoped ENNReal ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales

def martingaleCltTailSquare (δ x : ℝ) : ℝ := if δ < |x| then x^2 else 0

theorem martingaleCltTailSquare_nonneg (δ x : ℝ) : 0 ≤ martingaleCltTailSquare δ x := by
  unfold martingaleCltTailSquare
  split_ifs <;> positivity

theorem martingaleCltTailSquare_le (δ x : ℝ) : martingaleCltTailSquare δ x ≤ x^2 := by
  unfold martingaleCltTailSquare
  split_ifs <;> nlinarith [sq_nonneg x]

theorem martingaleClt_square_le_small_tail (δ x : ℝ) (hδ : 0 ≤ δ) :
    x^2 ≤ δ^2 + martingaleCltTailSquare δ x := by
  unfold martingaleCltTailSquare
  split_ifs with h
  · nlinarith [sq_nonneg δ]
  · have hle : |x| ≤ δ := le_of_not_gt h
    nlinarith [sq_abs x, sq_nonneg (δ - |x|), abs_nonneg x]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)

theorem martingaleCltTailSquare_integrable (f : Ω → ℝ) (hf : Measurable f)
    (hf2 : MemLp f 2 P) (δ : ℝ) : Integrable (fun ω => martingaleCltTailSquare δ (f ω)) P := by
  have hm : MeasurableSet {ω | δ < |f ω|} := by
    simpa only [Real.norm_eq_abs] using measurableSet_lt measurable_const hf.norm
  change Integrable (({ω | δ < |f ω|} : Set Ω).indicator (fun ω => f ω ^ 2)) P
  exact hf2.integrable_sq.indicator hm

def martingaleCltConditionalVariance (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (k : ℕ) : Ω → ℝ := P[(fun ω => (X k ω)^2) | ℱ k]

def martingaleCltConditionalTail (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (δ : ℝ) (k : ℕ) : Ω → ℝ := P[(fun ω => martingaleCltTailSquare δ (X k ω)) | ℱ k]

theorem martingaleCltConditionalVariance_nonneg (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (k : ℕ) : 0 ≤ᵐ[P] martingaleCltConditionalVariance P ℱ X k :=
  condExp_nonneg (.of_forall fun ω => sq_nonneg (X k ω))

theorem martingaleCltConditionalTail_nonneg (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (δ : ℝ) (k : ℕ) : 0 ≤ᵐ[P] martingaleCltConditionalTail P ℱ X δ k :=
  condExp_nonneg (.of_forall fun ω => martingaleCltTailSquare_nonneg δ (X k ω))

theorem martingaleCltConditionalTail_le_variance (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (δ : ℝ) (k : ℕ) :
    martingaleCltConditionalTail P ℱ X δ k ≤ᵐ[P] martingaleCltConditionalVariance P ℱ X k :=
  condExp_mono (martingaleCltTailSquare_integrable P _ (hX k) (hX2 k) δ)
    (hX2 k).integrable_sq (.of_forall fun ω => martingaleCltTailSquare_le δ (X k ω))

/-- The actual conditional estimate printed in part (b), including the
constant term and the strict tail convention. -/
theorem martingaleCltConditionalVariance_le_small_tail [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    martingaleCltConditionalVariance P ℱ X k ≤ᵐ[P]
      fun ω => δ^2 + martingaleCltConditionalTail P ℱ X δ k ω := by
  have ht := martingaleCltTailSquare_integrable P (X k) (hX k) (hX2 k) δ
  have hle := condExp_mono (m := ℱ k) (hX2 k).integrable_sq
    ((integrable_const (δ^2)).add ht)
    (.of_forall fun ω => martingaleClt_square_le_small_tail δ (X k ω) hδ)
  have ha := condExp_add (integrable_const (δ^2)) ht (ℱ k)
  have hc := condExp_const (μ := P) (ℱ.le k) (δ^2)
  filter_upwards [hle, ha] with ω hω haω
  change P[(fun ω => (X k ω)^2) | ℱ k] ω ≤ _
  change P[(fun _ : Ω => δ^2) + (fun ω => martingaleCltTailSquare δ (X k ω)) | ℱ k] ω = _ at haω
  rw [haω] at hω
  simpa only [Pi.add_apply, hc, martingaleCltConditionalTail] using hω

/-- The sum-of-squared-variances bound is derived, simultaneously outside
one null set, from the original actual conditional squares and tails. -/
theorem martingaleCltConditionalVariance_squares_bound [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ ω ∂P, (∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P ℱ X k ω)^2) ≤
      (δ^2 + martingaleCltPrefix (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n) *
        martingaleCltPrefix (fun k => martingaleCltConditionalVariance P ℱ X k ω) n := by
  have hv := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  have ht := ae_all_iff.mpr (martingaleCltConditionalTail_nonneg P ℱ X δ)
  have hs := ae_all_iff.mpr (martingaleCltConditionalVariance_le_small_tail P ℱ X hX hX2 δ hδ)
  filter_upwards [hv, ht, hs] with ω hvω htω hsω
  exact martingaleClt_variance_squares_le _ _ n δ hvω htω (fun k _ => hsω k)

end ProSto.Martingales
