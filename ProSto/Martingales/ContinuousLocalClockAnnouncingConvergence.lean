import ProSto.Martingales.ContinuousLocalClockAnnouncingGeometry

/-! Every raw sample of the actual finite lower-level announcing candidates
converges to the positive clock hit, including an infinite/empty hit. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_clockAnnouncer_tendsto {Ω : Type*} (C : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ha : 0<a) (ω : Ω) (hc : Continuous (fun t => C t ω))
    (hm : Monotone (fun t => C t ω)) (h0 : C 0 ω=0) :
    Tendsto (fun k => continuousLocal_clockAnnouncer C a k ω) atTop
      (𝓝 (brownianLevelHittingTime C a ω : WithTop ℝ≥0)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hbtop : b≠⊤ := ne_top_of_lt hb
    lift b to ℝ≥0 using hbtop with r hr
    have hCr : C r ω<a := by
      apply lt_of_not_ge
      intro h
      have hh := (continuousLocal_rawIncreasingHit_le_iff C ω hc hm h0 a ha.le r).mpr h
      exact (not_le_of_gt hb) hh
    have hβ := (continuousLocal_clockLowerLevel_tendsto a).eventually (Ioi_mem_nhds hCr)
    obtain ⟨N,hN⟩ := exists_nat_gt (r : ℝ)
    filter_upwards [hβ,eventually_ge_atTop N] with k hk hNk
    change (r : WithTop ℝ≥0) < min (brownianLevelHittingTime C (continuousLocal_clockLowerLevel a k) ω)
      (((k+1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
    refine lt_min ?_ ?_
    · apply lt_of_not_ge
      intro h
      have hh := (continuousLocal_rawIncreasingHit_le_iff C ω hc hm h0 _
        (continuousLocal_clockLowerLevel_pos a ha k).le r).mp h
      exact (not_le_of_gt hk) hh
    · have hcap : (r : ℝ)<((k+1 : ℕ) : ℝ) :=
        hN.trans_le (by exact_mod_cast Nat.le_trans hNk (Nat.le_succ k))
      exact_mod_cast hcap
  · intro b hb
    exact Eventually.of_forall (fun k => (continuousLocal_clockAnnouncer_lt C a ha ω hc hm h0 k).trans hb)

end
end ProSto.Martingales
