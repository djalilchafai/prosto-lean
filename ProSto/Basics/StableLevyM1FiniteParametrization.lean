import ProSto.Basics.StableLevyM1GraphClockFiberProgress

/-! Actual continuous nondecreasing onto completed-graph parametrizations
of finite marked-jump paths, derived from their listed knots. Positive,
negative, tied, cancelling and terminal jumps are all allowed. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1GraphFiberPoint_eq_current (x : StableLevyJ1Path) (t θ : StableLevyJ1Time)
    (h : stableLevyM1LeftValue x t = x.val t) :
    stableLevyM1GraphFiberPoint x t θ = stableLevyM1GraphCurrent x t := by
  apply StableLevyM1CompletedGraph.ext
  apply Prod.ext (show (stableLevyM1GraphFiberPoint x t θ).val.1 = t from rfl)
  change (1-θ.val)*stableLevyM1LeftValue x t+θ.val*x.val t = x.val t
  rw [h]
  ring

theorem stableLevyM1FiniteGraphCurve_surjective {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (hr0 : ∀ i,0 < r i)
    (hr : ∀ i,∃ j,u j = stableLevyM1UnitNNReal (r i)) :
    Surjective (stableLevyM1FiniteGraphCurve u c r z) := by
  intro q
  obtain ⟨θ,hθ⟩ := stableLevyM1GraphFiberPoint_covers (stableLevyM1FinitePath c r z) q
  let t := q.val.1
  let s := stableLevyM1GraphClockFiberParameter u hu0 hu1 t θ
  refine ⟨s,?_⟩
  have htime : stableLevyM1GraphClock u s = t := stableLevyM1GraphClockFiberParameter_time u hu0 hu1 t θ
  change stableLevyM1GraphFiberPoint _ (stableLevyM1GraphClock u s) _ = q
  rw [htime]
  by_cases hwidth : stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)
  · rw [stableLevyM1GraphClockFiberParameter_progress u hu0 hu1 t θ hwidth]
    exact hθ
  · have hneq (i : ι) : r i ≠ t := by
      intro he
      obtain ⟨j,hj⟩ := hr i
      rw [he] at hj
      exact hwidth (hj ▸ stableLevyM1Clock_listed_strict u j)
    have hleft : stableLevyM1LeftValue (stableLevyM1FinitePath c r z) t = (stableLevyM1FinitePath c r z).val t := by
      rw [stableLevyM1FinitePath_left_value c r z hr0]
      change c+∑ i,z i*(if r i < t then 1 else 0) = c+∑ i,z i*stableLevyJ1CutJump (r i) t
      apply congrArg (c+·)
      apply Finset.sum_congr rfl
      intro i hi
      rcases lt_or_gt_of_ne (hneq i) with hit | hit
      · simp only [ite_eq_left hit,stableLevyJ1CutJump,ite_eq_right (not_lt.mpr hit.le)]
      · simp only [ite_eq_right (not_lt.mpr hit.le),stableLevyJ1CutJump,ite_eq_left hit]
    rw [stableLevyM1GraphFiberPoint_eq_current _ t _ hleft]
    exact (stableLevyM1GraphFiberPoint_eq_current _ t θ hleft).symm.trans hθ

def stableLevyM1FiniteParametrization {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (hr0 : ∀ i,0 < r i)
    (hr : ∀ i,∃ j,u j = stableLevyM1UnitNNReal (r i)) :
    StableLevyM1Parametrization (stableLevyM1FinitePath c r z) where
  curve := stableLevyM1FiniteGraphCurve u c r z
  continuous := stableLevyM1FiniteGraphCurve_continuous u hu0 hu1 c r z hr0 hr
  monotone := stableLevyM1FiniteGraphCurve_mono u hu0 hu1 c r z
  surjective := stableLevyM1FiniteGraphCurve_surjective u hu0 hu1 c r z hr0 hr

end ProSto.Basics
