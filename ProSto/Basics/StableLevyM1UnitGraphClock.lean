import ProSto.Basics.StableLevyM1ClockGaps
import ProSto.Basics.StableLevyM1MonotoneGraphInverse

/-! Actual common graph clock on [0,1], with inverse fibers derived from
its right-continuity and left limits. Listed knots need not be distinct. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1UnitNNReal (t : StableLevyJ1Time) : ℝ≥0 := ⟨t.val,t.property.1⟩

theorem stableLevyM1UnitNNReal_continuous : Continuous stableLevyM1UnitNNReal :=
  continuous_subtype_val.subtype_mk _

theorem stableLevyM1UnitNNReal_strictMono : StrictMono stableLevyM1UnitNNReal := fun _ _ h => h

def stableLevyM1UnitClock (u : ℕ → ℝ≥0) : StableLevyJ1Path :=
  ⟨stableLevyM1ClockPlus u ∘ stableLevyM1UnitNNReal,
    stableLevy_isCadlag_comp_time (stableLevyM1ClockPlus_isCadlag u) _
      stableLevyM1UnitNNReal_continuous stableLevyM1UnitNNReal_strictMono⟩

theorem stableLevyM1UnitClock_left_value (u : ℕ → ℝ≥0) (hu : ∀ j,0 < u j) (t : StableLevyJ1Time) :
    stableLevyM1LeftValue (stableLevyM1UnitClock u) t =
      stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) := by
  by_cases ht : t = 0
  · subst t
    rw [stableLevyM1LeftValue_zero]
    exact (stableLevyM1ClockPlus_zero u hu).trans (stableLevyM1ClockMinus_zero u).symm
  · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,lt_of_le_of_ne bot_le (Ne.symm ht)⟩
    have hc : Tendsto stableLevyM1UnitNNReal (𝓝[<] t) (𝓝[<] stableLevyM1UnitNNReal t) :=
      tendsto_nhdsWithin_iff.mpr ⟨stableLevyM1UnitNNReal_continuous.continuousWithinAt.tendsto,by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact stableLevyM1UnitNNReal_strictMono hs⟩
    exact leftLim_eq_of_tendsto ((stableLevyM1ClockPlus_left_tendsto u _).comp hc)

def stableLevyM1GraphClock (u : ℕ → ℝ≥0) (s : StableLevyJ1Time) : StableLevyJ1Time :=
  stableLevyM1MonotoneGraphInverse (stableLevyM1UnitClock u) s

theorem stableLevyM1GraphClock_bounds (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (s : StableLevyJ1Time) :
    stableLevyM1ClockMinus u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) ≤ s.val ∧
      s.val ≤ stableLevyM1ClockPlus u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) := by
  have hm : Monotone (stableLevyM1UnitClock u).val :=
    ((stableLevyM1ClockPlus_strictMono u).comp stableLevyM1UnitNNReal_strictMono).monotone
  have h0 : (stableLevyM1UnitClock u).val 0 = 0 := stableLevyM1ClockPlus_zero u hu0
  have h1 : (stableLevyM1UnitClock u).val 1 = 1 := stableLevyM1ClockPlus_one u hu1
  have hh := stableLevyM1MonotoneGraphInverse_bounds _ hm h0 h1 s
  rw [stableLevyM1UnitClock_left_value u hu0] at hh
  exact hh

theorem stableLevyM1Clock_fiber_unique (u : ℕ → ℝ≥0) (s : ℝ) (r t : ℝ≥0)
    (hr : stableLevyM1ClockMinus u r ≤ s ∧ s ≤ stableLevyM1ClockPlus u r)
    (ht : stableLevyM1ClockMinus u t ≤ s ∧ s ≤ stableLevyM1ClockPlus u t) : r = t := by
  rcases lt_trichotomy r t with h | h | h
  · have hh := stableLevyM1Clock_fiber_strict_gap u r t h
    linarith [hr.2,ht.1]
  · exact h
  · have hh := stableLevyM1Clock_fiber_strict_gap u t r h
    linarith [ht.2,hr.1]

end ProSto.Basics
