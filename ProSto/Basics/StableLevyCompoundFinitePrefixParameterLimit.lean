import ProSto.Basics.StableLevyCompoundFinitePrefixWeakInputs
import ProSto.Basics.StableLevyCompoundFinitePrefixParameterMap

/-! Convergence of the actual finite arrival/mark vectors of varying
compound models, derived from primitive rate and mark-law convergence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCompoundFinitePrefixParameters_distribution (k : ℕ) (T : ℝ≥0)
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (r : ℕ → ℝ) (hr : ∀ n,0 < r n) (s : ℝ) (hs : 0 < s)
    (hμ : Tendsto μ atTop (𝓝 ν)) (hrlim : Tendsto r atTop (𝓝 s)) :
    letI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
    letI := stableLevyCompoundPathInput_probability ν s hs
    TendstoInDistribution (fun _ => stableLevyCompoundFinitePrefixParameters k T) atTop
      (stableLevyCompoundFinitePrefixParameters k T)
      (fun n => stableLevyCompoundPathInput (μ n) (r n)) (stableLevyCompoundPathInput ν s) := by
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
  haveI := stableLevyCompoundPathInput_probability ν s hs
  haveI (n : ℕ) := stableLevyCompoundFinitePrefixInput_probability (μ n) (r n) (hr n) k
  haveI := stableLevyCompoundFinitePrefixInput_probability ν s hs k
  have hh := (stableLevyCompoundFinitePrefixInput_distribution k μ ν r hr s hs hμ hrlim).continuous_comp
    (stableLevyCompoundPrefixParameterMap_continuous k T)
  have he (M : ProbabilityMeasure ℝ) (q : ℝ) (hq : 0 < q) :
      (stableLevyCompoundFinitePrefixInput M q k).map (stableLevyCompoundPrefixParameterMap k T) =
        (stableLevyCompoundPathInput M q).map (stableLevyCompoundFinitePrefixParameters k T) := by
    have heq : stableLevyCompoundFinitePrefixParameters k T =
        stableLevyCompoundPrefixParameterMap k T ∘ stableLevyCompoundFiniteWaitMarkPrefix k := by
      funext ω
      exact (stableLevyCompoundPrefixParameterMap_eq k T ω).symm
    rw [heq,← Measure.map_map (stableLevyCompoundPrefixParameterMap_continuous k T).measurable
      (stableLevyCompoundFiniteWaitMarkPrefix_measurable k),
      (stableLevyCompoundFiniteWaitMarkPrefix_hasLaw M q hq k).map_eq]
  exact stableLevy_distribution_transport_laws _ _ _ _ _ _ _ _ hh
    (fun _ => (stableLevyCompoundFinitePrefixParameters_measurable k T).aemeasurable)
    (stableLevyCompoundFinitePrefixParameters_measurable k T).aemeasurable
    (fun n => he (μ n) (r n) (hr n)) (he ν s hs)

end ProSto.Basics
