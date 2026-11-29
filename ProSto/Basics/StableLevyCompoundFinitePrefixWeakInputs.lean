import ProSto.Basics.StableLevyFiniteProductWeakConvergence
import ProSto.Basics.StableLevyExponentialRateWeakConvergence
import ProSto.Basics.StableLevyDistributionLawTransport
import ProSto.Basics.StableLevyCompoundFinitePrefixInputLaws
import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual finite exponential-wait/mark product inputs converge as their
positive rates and mark laws converge. Independence is built into these
finite products, and the empty prefix is included. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCompoundFinitePrefixInput_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hr : 0 < r) (k : ℕ) : IsProbabilityMeasure (stableLevyCompoundFinitePrefixInput μ r k) := by
  haveI := isProbabilityMeasure_expMeasure hr
  unfold stableLevyCompoundFinitePrefixInput
  infer_instance

theorem stableLevyCompoundFinitePrefixInput_distribution (k : ℕ)
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (r : ℕ → ℝ) (hr : ∀ n,0 < r n) (s : ℝ) (hs : 0 < s)
    (hμ : Tendsto μ atTop (𝓝 ν)) (hrlim : Tendsto r atTop (𝓝 s)) :
    letI (n : ℕ) := stableLevyCompoundFinitePrefixInput_probability (μ n) (r n) (hr n) k
    letI := stableLevyCompoundFinitePrefixInput_probability ν s hs k
    TendstoInDistribution (fun _ (x : (Fin k → ℝ) × (Fin k → ℝ)) => x) atTop id
      (fun n => stableLevyCompoundFinitePrefixInput (μ n) (r n) k) (stableLevyCompoundFinitePrefixInput ν s k) := by
  haveI (n : ℕ) := stableLevyCompoundFinitePrefixInput_probability (μ n) (r n) (hr n) k
  haveI := stableLevyCompoundFinitePrefixInput_probability ν s hs k
  let ρ : ℕ → Fin k ⊕ Fin k → ProbabilityMeasure ℝ :=
    fun n => Sum.elim (fun _ => stableLevyExponentialProbability (r n) (hr n)) (fun _ => μ n)
  let τ : Fin k ⊕ Fin k → ProbabilityMeasure ℝ :=
    Sum.elim (fun _ => stableLevyExponentialProbability s hs) (fun _ => ν)
  have hρ (i : Fin k ⊕ Fin k) : Tendsto (fun n => ρ n i) atTop (𝓝 (τ i)) := by
    cases i with
    | inl i => exact stableLevy_exponential_rate_weak_limit r hr s hs hrlim
    | inr i => exact hμ
  let F := (Homeomorph.sumPiEquivProdPi (Fin k) (Fin k) (fun _ => ℝ))
  have hh := (stableLevy_finite_product_distribution ρ τ hρ).continuous_comp F.continuous
  apply stableLevy_distribution_transport_laws _ _ _ _ _ _ _ _ hh (fun _ => measurable_id.aemeasurable) measurable_id.aemeasurable
  · intro n
    rw [Measure.map_id]
    exact (measurePreserving_sumPiEquivProdPi (fun i => (ρ n i : Measure ℝ))).map_eq
  · rw [Measure.map_id]
    exact (measurePreserving_sumPiEquivProdPi (fun i => (τ i : Measure ℝ))).map_eq

end ProSto.Basics
