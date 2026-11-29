import ProSto.Basics.StableDomainOfAttractionActualTails

/-! Standard tail-based hypotheses for the corrected non-Gaussian stable
companion. They refer only to actual original-law tails: regular variation
of the absolute tail and a one-sided tail balance. In particular they do
not assume a stable law, a characteristic-function limit, tightness, or a
process limit. `0<α<2` deliberately excludes the Gaussian boundary; an
infinite second moment alone does not exclude that boundary. The case
`α=1` and fully one-sided balances `p=0,1` remain permitted. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

structure StableDomainOfAttractionTails (μ : Measure ℝ) (α p : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_two : α < 2
  balance_nonneg : 0 ≤ p
  balance_le_one : p ≤ 1
  absolute_tail_pos : ∀ᶠ x : ℝ in atTop, 0 < stableDomainAbsoluteTail μ x
  regular_variation : ∀ r : ℝ, 0 < r →
    Tendsto (fun x => stableDomainAbsoluteTail μ (r*x)/stableDomainAbsoluteTail μ x)
      atTop (𝓝 (r^(-α)))
  positive_balance : Tendsto
    (fun x => stableDomainPositiveTail μ x/stableDomainAbsoluteTail μ x) atTop (𝓝 p)

/-- A positive-all-indices normalization expressed solely through original
law tails. Existence of such a sequence from the tail hypothesis is a
remaining prerequisite, not assumed existence of a distributional limit. -/
structure StableDomainOfAttractionNormalization (μ : Measure ℝ) (a : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < a n
  diverges : Tendsto a atTop atTop
  tail_scale : Tendsto (fun n : ℕ => (n : ℝ)*stableDomainAbsoluteTail μ (a n)) atTop (𝓝 1)

theorem StableDomainOfAttractionTails.negative_balance {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    Tendsto (fun x => stableDomainNegativeTail μ x/stableDomainAbsoluteTail μ x)
      atTop (𝓝 (1-p)) := by
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub h.positive_balance
  apply hh.congr'
  filter_upwards [h.absolute_tail_pos,eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have he := stableDomain_absolute_tail_split μ x hx0
  field_simp [hx.ne']
  linarith

end ProSto.Basics
