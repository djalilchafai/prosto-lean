import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Infinite products of independent bounded random variables

Source: the footnote in the proof of Lemma `exp-compet`,
`ch-poisson.tex`, lines 1851–1860. The course factors finite products by
independence and then passes to the limit for variables in `[0,1]`. This module
formalizes that expectation-limit step; it does not yet identify the random
product of the competing clocks with the winning-index event.
-/

open MeasureTheory ProbabilityTheory Filter

namespace ProSto.Poisson

/-- The finite partial product used in the countable-product footnote. -/
def independentProductPartial {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∏ i ∈ Finset.range n, X i ω

/-- Finite product expectations factor for an independent family, in the
finite-index order used before the course's limit passage. -/
theorem independentProductPartial_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hIndep : iIndepFun X μ) (n : ℕ) :
    ∫ ω, independentProductPartial X n ω ∂μ =
      ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ := by
  let s := Finset.range n
  have hfinite := hIndep.restrict s
  have hfactor := hfinite.integral_fun_prod_eq_prod_integral
    (fun i => hX i.1)
  calc
    ∫ ω, independentProductPartial X n ω ∂μ =
        ∫ ω, ∏ i : {i // i ∈ s}, X i.1 ω ∂μ := by
          congr 1
          funext ω
          symm
          exact Finset.prod_coe_sort s (fun i => X i ω)
    _ = ∏ i : {i // i ∈ s}, ∫ ω, X i.1 ω ∂μ := by
          simpa [s] using hfactor
    _ = ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ :=
          Finset.prod_coe_sort (Finset.range n) (fun i => ∫ ω, X i ω ∂μ)

private theorem real_partial_product_nonneg_le_one
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    0 ≤ ∏ i ∈ Finset.range n, f i ∧ ∏ i ∈ Finset.range n, f i ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i hi => (hf i).1)
  · exact Finset.prod_le_one₀ (fun i hi => (hf i).1) (fun i hi => (hf i).2)

private theorem real_partial_product_antitone
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Antitone (fun n => ∏ i ∈ Finset.range n, f i) := by
  intro m n hmn
  have hn : n = m + (n - m) := by omega
  rw [hn]
  dsimp
  rw [Finset.prod_range_add]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg (fun i hi => (hf i).1))
    (Finset.prod_le_one₀ (fun i hi => (hf (m + i)).1)
      (fun i hi => (hf (m + i)).2))

/-- Countable-product limit from the course's note: for independent random
variables in `[0,1]`, expectations of the finite products converge to the
expectation of the pointwise decreasing product; finite independence then
identifies that value with the limit of the products of expectations. -/
theorem independent_bounded_product_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hNonneg : ∀ i, 0 ≤ᵐ[μ] X i) (hLeOne : ∀ i, X i ≤ᵐ[μ] 1) :
    ∫ ω, (⨅ n, independentProductPartial X n ω) ∂μ =
      ⨅ n, ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ := by
  have hBounds : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω ∧ X i ω ≤ 1 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hNonneg i, hLeOne i] with ω h0 h1
    exact ⟨h0, h1⟩
  have hpartialBounds (ω : Ω) (hω : ∀ i, 0 ≤ X i ω ∧ X i ω ≤ 1) (n : ℕ) :
      0 ≤ independentProductPartial X n ω ∧ independentProductPartial X n ω ≤ 1 := by
    simpa [independentProductPartial] using
      real_partial_product_nonneg_le_one (fun i => X i ω) hω n
  have hXintegrable (i : ℕ) : Integrable (X i) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (hX i)
    filter_upwards [hNonneg i, hLeOne i] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hExpectedBounds : ∀ i, 0 ≤ ∫ ω, X i ω ∂μ ∧
      (∫ ω, X i ω ∂μ) ≤ 1 := by
    intro i
    constructor
    · exact integral_nonneg_of_ae (hNonneg i)
    · calc
        ∫ ω, X i ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono_ae (hXintegrable i) (integrable_const 1) (hLeOne i)
        _ = 1 := by simp
  have hExpAntitone := real_partial_product_antitone
    (fun i => ∫ ω, X i ω ∂μ) hExpectedBounds
  have hExpTendsto : Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ) atTop
      (nhds (⨅ n, ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ)) :=
    tendsto_atTop_ciInf hExpAntitone ⟨0, by
      rintro y ⟨n, rfl⟩
      exact (real_partial_product_nonneg_le_one
        (fun i => ∫ ω, X i ω ∂μ) hExpectedBounds n).1⟩
  have hFmeas (n : ℕ) : AEStronglyMeasurable
      (independentProductPartial X n) μ := by
    exact Finset.aestronglyMeasurable_fun_prod (Finset.range n)
      (fun i hi => hX i)
  have hBound : ∀ n, ∀ᵐ ω ∂μ,
      ‖independentProductPartial X n ω‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [hBounds] with ω hω
    have hb := hpartialBounds ω hω n
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hLim : ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun n => independentProductPartial X n ω) atTop
        (nhds (⨅ n, independentProductPartial X n ω)) := by
    filter_upwards [hBounds] with ω hω
    exact tendsto_atTop_ciInf
      (real_partial_product_antitone (fun i => X i ω) (fun i => hω i))
      ⟨0, by
        rintro y ⟨n, rfl⟩
        exact (real_partial_product_nonneg_le_one (fun i => X i ω)
          (fun i => hω i) n).1⟩
  have hDCT := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => (1 : ℝ)) hFmeas (integrable_const 1) hBound hLim
  have hDCT' : Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, ∫ ω, X i ω ∂μ) atTop
      (nhds (∫ ω, (⨅ n, independentProductPartial X n ω) ∂μ)) := by
    convert hDCT using 1
    funext n
    exact (independentProductPartial_integral μ X hX hIndep n).symm
  exact tendsto_nhds_unique hDCT' hExpTendsto

end ProSto.Poisson
