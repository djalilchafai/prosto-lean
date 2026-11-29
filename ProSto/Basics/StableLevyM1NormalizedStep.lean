import ProSto.Basics.StableLevyM1NormalizedPolygon

/-! The actual finite-horizon floor-step walk, obtained from its actual
finite cut model with the exact terminal interpolation remainder removed.
No jump-density or trajectory representation is assumed. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1NormalizedPolygon_tick (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (j : Fin (⌊q⌋₊+1)) :
    (stableLevyM1NormalizedPolygon w q hq).val (stableLevyM1RegularTick q hq j) = ∑ i ∈ Finset.range j.val,w i := by
  change ProSto.Brownian.donskerPolygonal w (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal (stableLevyM1RegularTick q hq j)) = _
  have he : stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal (stableLevyM1RegularTick q hq j) = (j.val : ℝ≥0) :=
    NNReal.eq (stableLevyM1RegularTick_mul q hq j)
  rw [he,ProSto.Brownian.donskerPolygonal_nat]

theorem stableLevyM1NormalizedPolygon_terminal (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    (stableLevyM1NormalizedPolygon w q hq).val 1 = (∑ i ∈ Finset.range ⌊q⌋₊,w i)+(q-⌊q⌋₊)*w ⌊q⌋₊ := by
  change ProSto.Brownian.donskerPolygonal w (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal 1) = _
  have he : stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal 1 = stableLevyM1PositiveNNReal q hq := by
    apply NNReal.eq
    change q*(1 : ℝ) = q
    ring
  rw [he]
  rfl

def stableLevyM1NormalizedFloorPolygon (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) : StableLevyJ1Path :=
  stableLevyM1FiniteCutPath (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq)
    (stableLevyM1NormalizedPolygon w q hq).val

theorem stableLevyM1NormalizedFloorPolygon_nonterminal (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (t : StableLevyJ1Time) (ht : t < 1) :
    (stableLevyM1NormalizedFloorPolygon w q hq).val t = ∑ i ∈ Finset.range ⌊q*t.val⌋₊,w i := by
  rw [stableLevyM1NormalizedFloorPolygon,stableLevyM1FiniteCutPath_apply,stableLevyM1RegularCutFloor q hq t ht,
    stableLevyM1NormalizedPolygon_tick]
  rfl

def stableLevyM1NormalizedTerminalRemainder (w : ℕ → ℝ) (q : ℝ) : ℝ := (q-⌊q⌋₊)*w ⌊q⌋₊

def stableLevyM1NormalizedStep (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) : StableLevyJ1Path :=
  ⟨fun t => (stableLevyM1NormalizedFloorPolygon w q hq).val t-
    stableLevyM1NormalizedTerminalRemainder w q*stableLevyJ1CutJump 1 t,
    (stableLevyM1NormalizedFloorPolygon w q hq).cadlag.continuous_comp₂
      ((stableLevyJ1SingleJump 1 (stableLevyM1NormalizedTerminalRemainder w q)).cadlag) continuous_sub⟩

theorem stableLevyM1NormalizedStep_apply (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) (t : StableLevyJ1Time) :
    (stableLevyM1NormalizedStep w q hq).val t = ∑ i ∈ Finset.range ⌊q*t.val⌋₊,w i := by
  by_cases ht : t = 1
  · subst t
    change (stableLevyM1NormalizedFloorPolygon w q hq).val 1-
      stableLevyM1NormalizedTerminalRemainder w q*stableLevyJ1CutJump 1 1 = _
    rw [stableLevyM1NormalizedFloorPolygon,stableLevyM1FiniteCutPath_apply,
      stableLevyM1FiniteCutFloor_at_cut _ _ 1 (stableLevyM1RegularCutSet_one q hq),stableLevyM1NormalizedPolygon_terminal]
    change (∑ i ∈ Finset.range ⌊q⌋₊,w i)+(q-⌊q⌋₊)*w ⌊q⌋₊-(q-⌊q⌋₊)*w ⌊q⌋₊*(if (1 : StableLevyJ1Time) < 1 then 0 else 1) = _
    simp
  · have ht1 : t < 1 := lt_of_le_of_ne t.property.2 ht
    change (stableLevyM1NormalizedFloorPolygon w q hq).val t-
      stableLevyM1NormalizedTerminalRemainder w q*stableLevyJ1CutJump 1 t = _
    rw [stableLevyM1NormalizedFloorPolygon_nonterminal w q hq t ht1]
    simp only [stableLevyJ1CutJump,ite_eq_left ht1,mul_zero,sub_zero]

end ProSto.Basics
