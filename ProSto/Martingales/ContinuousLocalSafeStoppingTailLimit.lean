import ProSto.Martingales.ContinuousLocalSafeCountableStoppingSelection

/-! Actual countable stopping tail selections and their convergence on the
explicit infinitely-early-candidate event. That event must be derived from
primitive approximation data in the probabilistic construction. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_safeStoppingTail {Ω : Type*} (s : ℕ → Ω → WithTop ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (r : ℕ → Ω → WithTop ℝ≥0) (m : ℕ) : Ω → WithTop ℝ≥0 :=
  continuousLocal_safeStoppingSelector (fun k => s (m+k)) τ (r m)

 theorem continuousLocal_stopping_shift_tendsto {Ω : Type*} (s : ℕ → Ω → WithTop ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hlim : ∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω)))
    (m : ℕ) (ω : Ω) : Tendsto (fun k => s (m+k) ω) atTop (𝓝 (τ ω)) := by
  have hh := (hlim ω).comp (tendsto_add_atTop_nat m)
  convert hh using 1
  funext k
  change s (m+k) ω=s (k+m) ω
  rw [Nat.add_comm]

 theorem continuousLocal_safeStoppingTail_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (s : ℕ → Ω → WithTop ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (r : ℕ → Ω → WithTop ℝ≥0) (hs : ∀ k, IsStoppingTime F (s k)) (hτ : IsStoppingTime F τ)
    (hr : ∀ m, IsStoppingTime F (r m)) (hle : ∀ m, τ ≤ r m)
    (hlim : ∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω))) (m : ℕ) :
    IsStoppingTime F (continuousLocal_safeStoppingTail s τ r m) :=
  continuousLocal_safeStoppingSelector_isStoppingTime F _ τ (r m) (fun k => hs (m+k)) hτ (hr m)
    (hle m) (continuousLocal_stopping_shift_tendsto s τ hlim m)

 theorem continuousLocal_safeStoppingTail_countable_range {Ω : Type*}
    (s : ℕ → Ω → WithTop ℝ≥0) (τ : Ω → WithTop ℝ≥0) (r : ℕ → Ω → WithTop ℝ≥0)
    (hs : ∀ k, (range (s k)).Countable) (hr : ∀ m, (range (r m)).Countable)
    (hlim : ∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω))) (m : ℕ) :
    (range (continuousLocal_safeStoppingTail s τ r m)).Countable :=
  continuousLocal_safeStoppingSelector_countable_range _ τ (r m) (fun k => hs (m+k)) (hr m)
    (continuousLocal_stopping_shift_tendsto s τ hlim m)

 theorem continuousLocal_safeStoppingTail_tendsto {Ω : Type*}
    (s : ℕ → Ω → WithTop ℝ≥0) (τ : Ω → WithTop ℝ≥0) (r : ℕ → Ω → WithTop ℝ≥0)
    (ω : Ω) (hlim : Tendsto (fun k => s k ω) atTop (𝓝 (τ ω)))
    (hEarly : ∀ m, ∃ k, s (m+k) ω < τ ω) :
    Tendsto (fun m => continuousLocal_safeStoppingTail s τ r m ω) atTop (𝓝 (τ ω)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hbc,hcτ⟩ := exists_between hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hcτ))
    filter_upwards [eventually_ge_atTop N] with m hm
    apply lt_of_lt_of_le hbc
    apply le_iInf
    intro j
    have hn : ω ∉ continuousLocal_noEarlyCandidate (fun k => s (m+k)) τ := by
      intro h
      obtain ⟨k,hk⟩ := hEarly m
      exact (not_le_of_gt hk) (h k)
    cases j with
    | zero =>
      change c ≤ continuousLocal_stoppingEventGate (r m) (continuousLocal_noEarlyCandidate (fun k => s (m+k)) τ) ω
      rw [continuousLocal_stoppingEventGate,ite_eq_right hn]
      exact le_top
    | succ j =>
      change c ≤ if s (m+j) ω < τ ω then s (m+j) ω else ⊤
      split_ifs
      · exact (hN (m+j) (by omega)).le
      · exact le_top
  · intro b hb
    exact Eventually.of_forall (fun m =>
      (continuousLocal_safeStoppingSelector_lt (fun k => s (m+k)) τ (r m) ω (hEarly m)).trans hb)

end
end ProSto.Martingales
