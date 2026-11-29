import ProSto.Basics.StableLevyCompoundFinitePrefixTrajectoryLimit
import ProSto.Basics.StableLevyCompoundPrefixIntegralError
import ProSto.Basics.StableLevyDistributionBoundedTests

/-! Genuine weak finite-horizon J1 convergence of actual compound paths
under positive rate and weak mark-law convergence. Finite-prefix limits
and the derived count-tail estimate remove the prefix. No path tightness,
path-law convergence, or mark moment is a premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

theorem stableLevyCompound_J1_distribution (T : ℝ≥0) (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (r : ℕ → ℝ) (hr : ∀ n,0 < r n) (s : ℝ) (hs : 0 < s)
    (hμ : Tendsto μ atTop (𝓝 ν)) (hrlim : Tendsto r atTop (𝓝 s)) :
    letI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
    letI := stableLevyCompoundPathInput_probability ν s hs
    TendstoInDistribution (fun _ => stableLevyCompoundJ1Trajectory T) atTop
      (stableLevyCompoundJ1Trajectory T)
      (fun n => stableLevyCompoundPathInput (μ n) (r n)) (stableLevyCompoundPathInput ν s) := by
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
  haveI := stableLevyCompoundPathInput_probability ν s hs
  apply stableLevy_distribution_of_bounded_test_tendsto _ _ _ _
    (fun _ => (stableLevyCompoundJ1Trajectory_measurable T).aemeasurable)
    (stableLevyCompoundJ1Trajectory_measurable T).aemeasurable
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := 2*‖f‖*(s+1)*(T : ℝ)
  have hlimC : Tendsto (fun k : ℕ => C/((k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := ((tendsto_order.mp hlimC).2 (ε/4) (by positivity)).exists
  let k := K+1
  have hk : 0 < k := Nat.succ_pos K
  have hkb : C/(k : ℝ) < ε/4 := by simpa only [k,Nat.cast_add,Nat.cast_one] using hK
  have hprefix := stableLevy_distribution_bounded_test_tendsto _ _ _ _
    (stableLevyCompoundFinitePrefix_J1_distribution k T hT μ ν r hr s hs hμ hrlim) f
  have hclose := (Metric.tendsto_nhds.mp hprefix) (ε/4) (by positivity)
  have hrbound := (tendsto_order.mp hrlim).2 (s+1) (by linarith)
  filter_upwards [hclose,hrbound] with n hn hnr
  rw [Real.dist_eq] at hn ⊢
  let A := ∫ ω,f (stableLevyCompoundJ1Trajectory T ω) ∂stableLevyCompoundPathInput (μ n) (r n)
  let Ak := ∫ ω,f (stableLevyCompoundFinitePrefixJ1Trajectory k T ω) ∂stableLevyCompoundPathInput (μ n) (r n)
  let Z := ∫ ω,f (stableLevyCompoundJ1Trajectory T ω) ∂stableLevyCompoundPathInput ν s
  let Zk := ∫ ω,f (stableLevyCompoundFinitePrefixJ1Trajectory k T ω) ∂stableLevyCompoundPathInput ν s
  have hsource : |A-Ak| < ε/4 := by
    rw [abs_sub_comm]
    apply (stableLevyCompound_prefix_integral_error (μ n) (r n) (hr n) T hT k hk f).trans_lt
    apply lt_of_le_of_lt _ hkb
    dsimp only [C]
    have hh := mul_le_mul_of_nonneg_left hnr.le (show 0 ≤ 2*‖f‖*(T : ℝ)/(k : ℝ) by positivity)
    convert hh using 1 <;> ring
  have htarget : |Zk-Z| < ε/4 := by
    apply (stableLevyCompound_prefix_integral_error ν s hs T hT k hk f).trans_lt
    apply lt_of_le_of_lt _ hkb
    dsimp only [C]
    have hh := mul_le_mul_of_nonneg_left (show s ≤ s+1 by linarith) (show 0 ≤ 2*‖f‖*(T : ℝ)/(k : ℝ) by positivity)
    convert hh using 1 <;> ring
  have hmiddle : |Ak-Zk| < ε/4 := hn
  have htriangle : |A-Z| ≤ |A-Ak|+|Ak-Zk|+|Zk-Z| := by
    have h₁ := abs_sub_le A Ak Z
    have h₂ := abs_sub_le Ak Zk Z
    linarith
  change |A-Z| < ε
  linarith

end ProSto.Basics
