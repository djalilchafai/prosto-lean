import ProSto.Brownian.LLIArbitraryInitialValue

/-! The fixed-time clause of regbm, from the source stationary-increment
shift. Its quantifier is for each fixed s, almost surely. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem regbm_fixed_time {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hm : ∀t,Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀s t : ℝ≥0,s≤t→HasLaw (fun ω=>B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P,Continuous (fun t=>B t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P,
      liminf (fun t : ℝ≥0=>(((B (s+t) ω-B s ω)/lliSmallTimeScale t:ℝ):EReal))
        (𝓝[>] (0:ℝ≥0)) = -1 ∧
      limsup (fun t : ℝ≥0=>(((B (s+t) ω-B s ω)/lliSmallTimeScale t:ℝ):EReal))
        (𝓝[>] (0:ℝ≥0)) = 1 := by
  have hC := lli_center_isBrownian hi hl hc
  have hS : IsBrownianReal (fun t ω=>B (s+t) ω-B s ω) P := by
    convert hC.shift s using 1
    funext t ω
    ring
  exact lli_small_time_standard P _ hS (fun t=>(hm (s+t)).sub (hm s))
end ProSto.Brownian
