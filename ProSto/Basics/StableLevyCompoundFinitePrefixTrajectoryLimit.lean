import ProSto.Basics.StableLevyCompoundFinitePrefixParameterLimit
import ProSto.Basics.StableLevyCompoundFinitePrefixPaths

/-! Genuine weak J1 convergence of actual finite compound-process
prefixes. Only positive rate convergence and weak mark-law convergence
are assumed; the actual finite parameter limit and null boundary
conditions are derived from the constructed original clocks. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCompoundFinitePrefix_J1_distribution (k : ℕ) (T : ℝ≥0) (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (r : ℕ → ℝ) (hr : ∀ n,0 < r n) (s : ℝ) (hs : 0 < s)
    (hμ : Tendsto μ atTop (𝓝 ν)) (hrlim : Tendsto r atTop (𝓝 s)) :
    letI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
    letI := stableLevyCompoundPathInput_probability ν s hs
    TendstoInDistribution (fun _ => stableLevyCompoundFinitePrefixJ1Trajectory k T) atTop
      (stableLevyCompoundFinitePrefixJ1Trajectory k T)
      (fun n => stableLevyCompoundPathInput (μ n) (r n)) (stableLevyCompoundPathInput ν s) := by
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
  haveI := stableLevyCompoundPathInput_probability ν s hs
  exact stableLevy_finite_jump_J1_distribution_of_parameter_convergence k _ _ _ _
    (stableLevyCompoundFinitePrefixParameters_distribution k T μ ν r hr s hs hμ hrlim)
    (stableLevyCompoundFinitePrefixParameters_good_ae ν s hs k T hT)

end ProSto.Basics
