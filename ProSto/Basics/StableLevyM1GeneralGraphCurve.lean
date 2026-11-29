import ProSto.Basics.StableLevyM1FiniteParametrization

/-! The common-clock graph curve for an arbitrary actual cadlag path.
Monotonicity is unconditional. Continuity is transferred from genuine
uniform path approximations, using the derived left-limit bound. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1GraphCurve (x : StableLevyJ1Path) (u : ℕ → ℝ≥0) (s : StableLevyJ1Time) :
    StableLevyM1CompletedGraph x :=
  stableLevyM1GraphFiberPoint x (stableLevyM1GraphClock u s)
    (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s)

theorem stableLevyM1GraphCurve_mono (x : StableLevyJ1Path) (u : ℕ → ℝ≥0)
    (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) : Monotone (stableLevyM1GraphCurve x u) := by
  intro s t hst
  have hclock := stableLevyM1GraphClock_mono u hu0 hu1 hst
  rcases lt_or_eq_of_le hclock with hclock | hclock
  · exact (stableLevyM1Graph_le_iff _ _ _).mpr (Or.inl hclock)
  · change stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u s) _ ≤ stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u t) _
    rw [hclock]
    exact stableLevyM1GraphFiberPoint_mono _ _ (stableLevyM1GraphClockRamp_mono u _ hst)

theorem stableLevyM1GraphCurve_continuous_of_uniform_approximation
    (x : StableLevyJ1Path) (y : ℕ → StableLevyJ1Path) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hb : ∀ n t,dist ((y n).val t) (x.val t) ≤ ε n)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hc : ∀ n,Continuous (fun s => (stableLevyM1GraphCurve (y n) u s).val)) :
    Continuous (fun s => (stableLevyM1GraphCurve x u s).val) := by
  have hUnif : TendstoUniformly (fun n s => (stableLevyM1GraphCurve (y n) u s).val.2)
      (fun s => (stableLevyM1GraphCurve x u s).val.2) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [(tendsto_order.mp hε).2 δ hδ] with n hn
    intro s
    rw [dist_comm]
    exact (stableLevyM1GraphFiberPoint_dist_bound (y n) x (ε n) (hb n) _ _).trans_lt hn
  have hvalue : Continuous (fun s => (stableLevyM1GraphCurve x u s).val.2) :=
    hUnif.continuous (Frequently.of_forall (fun n => (hc n).snd))
  exact (stableLevyM1GraphClock_continuous u hu0 hu1).prodMk hvalue

theorem stableLevyM1GraphCurve_surjective_of_jump_clock
    (x : StableLevyJ1Path) (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hjump : ∀ t : StableLevyJ1Time,
      ¬stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t) →
        stableLevyM1LeftValue x t = x.val t) : Surjective (stableLevyM1GraphCurve x u) := by
  intro q
  obtain ⟨θ,hθ⟩ := stableLevyM1GraphFiberPoint_covers x q
  let t := q.val.1
  let s := stableLevyM1GraphClockFiberParameter u hu0 hu1 t θ
  refine ⟨s,?_⟩
  change stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u s) _ = q
  rw [stableLevyM1GraphClockFiberParameter_time u hu0 hu1 t θ]
  by_cases hwidth : stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)
  · rw [stableLevyM1GraphClockFiberParameter_progress u hu0 hu1 t θ hwidth]
    exact hθ
  · have hleft := hjump t hwidth
    rw [stableLevyM1GraphFiberPoint_eq_current _ t _ hleft]
    exact (stableLevyM1GraphFiberPoint_eq_current _ t θ hleft).symm.trans hθ

end ProSto.Basics
