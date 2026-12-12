import ProSto.Basics.StableLevyM1FinitePathLeftValues

/-! An actual continuous curve for every finite marked-jump path whose
knots occur in the common clock. Its graph membership is derived by the
exact ordered-fiber formula, with ties and negative marks allowed. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1Clock_listed_strict (u : ℕ → ℝ≥0) (j : ℕ) :
    stableLevyM1ClockMinus u (u j) < stableLevyM1ClockPlus u (u j) := by
  have hh := stableLevyM1Clock_listed_atom_width u j
  have hp := stableLevyM1ClockWeight_pos j
  linarith

def stableLevyM1FiniteGraphCurveValue {ι : Type*} [Fintype ι] (u : ℕ → ℝ≥0)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (s : StableLevyJ1Time) : ℝ :=
  c+∑ i,z i*(stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (r i)) s).val

theorem stableLevyM1FiniteGraphCurveValue_continuous {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) :
    Continuous (stableLevyM1FiniteGraphCurveValue u c r z) := by
  unfold stableLevyM1FiniteGraphCurveValue
  have h := fun i => stableLevyM1GraphClockRamp_continuous u (stableLevyM1UnitNNReal (r i))
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_subtypeVal.comp (h i)))

theorem stableLevyM1GraphClockRamp_fiber_identity (u : ℕ → ℝ≥0)
    (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) (r s : StableLevyJ1Time)
    (hr : ∃ j,u j = stableLevyM1UnitNNReal r) :
    (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal r) s).val =
      (1-(stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val)*
        (if r < stableLevyM1GraphClock u s then 1 else 0)+
      (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val*
        stableLevyJ1CutJump r (stableLevyM1GraphClock u s) := by
  obtain ⟨j,hj⟩ := hr
  have hwidth : stableLevyM1ClockMinus u (stableLevyM1UnitNNReal r) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal r) :=
    hj ▸ stableLevyM1Clock_listed_strict u j
  rcases lt_trichotomy r (stableLevyM1GraphClock u s) with h | h | h
  · rw [stableLevyM1GraphClockRamp_of_earlier_knot u hu0 hu1 _ s hwidth h]
    simp only [show (1 : StableLevyJ1Time).val = (1 : ℝ) from rfl,ite_eq_left h,stableLevyJ1CutJump,ite_eq_right (not_lt.mpr h.le),mul_one]
    ring
  · subst r
    simp [stableLevyJ1CutJump]
  · rw [stableLevyM1GraphClockRamp_of_later_knot u hu0 hu1 _ s h]
    simp only [show (0 : StableLevyJ1Time).val = (0 : ℝ) from rfl,ite_eq_right (not_lt.mpr h.le),stableLevyJ1CutJump,ite_eq_left h,mul_zero,add_zero]

theorem stableLevyM1FiniteGraphCurveValue_fiber_identity {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (hr0 : ∀ i,0 < r i)
    (hr : ∀ i,∃ j,u j = stableLevyM1UnitNNReal (r i)) (s : StableLevyJ1Time) :
    stableLevyM1FiniteGraphCurveValue u c r z s =
      (stableLevyM1GraphFiberPoint (stableLevyM1FinitePath c r z) (stableLevyM1GraphClock u s)
        (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s)).val.2 := by
  change _ = (1-(stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val)*
    stableLevyM1LeftValue (stableLevyM1FinitePath c r z) (stableLevyM1GraphClock u s)+
    (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val*
      (stableLevyM1FinitePath c r z).val (stableLevyM1GraphClock u s)
  rw [stableLevyM1FinitePath_left_value c r z hr0]
  change c+∑ i,z i*(stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (r i)) s).val =
    (1-(stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val)*
      (c+∑ i,z i*(if r i < stableLevyM1GraphClock u s then 1 else 0))+
    (stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) s).val*
      (c+∑ i,z i*stableLevyJ1CutJump (r i) (stableLevyM1GraphClock u s))
  simp_rw [stableLevyM1GraphClockRamp_fiber_identity u hu0 hu1 _ s (hr _),mul_add,
    Finset.sum_add_distrib]
  simp_rw [← mul_assoc,mul_comm (z _) (1-_),mul_comm (z _) (stableLevyM1GraphClockRamp u _ s).val,
    mul_assoc,← Finset.mul_sum]
  ring

end ProSto.Basics
