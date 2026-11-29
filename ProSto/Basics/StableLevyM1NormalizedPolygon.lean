import ProSto.Basics.StableLevyM1RegularGridCells

/-! The literal interpolated walk on an actual finite normalized grid.
Affine interpolation on every predecessor cell, including the partial
last cell and its closed endpoint, follows from the printed formula. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyM1PositiveNNReal (q : ℝ) (hq : 0 < q) : ℝ≥0 := ⟨q,hq.le⟩

def stableLevyM1NormalizedPolygon (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) : StableLevyJ1Path :=
  ⟨fun t => ProSto.Brownian.donskerPolygonal w (stableLevyM1PositiveNNReal q hq*stableLevyM1UnitNNReal t),
    ((ProSto.Brownian.donskerPolygonal_continuous w).comp
      (continuous_const.mul stableLevyM1UnitNNReal_continuous)).isCadlag⟩

theorem stableLevyM1NormalizedPolygon_continuous (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    Continuous (stableLevyM1NormalizedPolygon w q hq).val :=
  (ProSto.Brownian.donskerPolygonal_continuous w).comp (continuous_const.mul stableLevyM1UnitNNReal_continuous)

theorem stableLevyM1NormalizedPolygon_on_cell (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (k : ℕ) (s : StableLevyJ1Time) (hlo : (k : ℝ) ≤ q*s.val) (hhi : q*s.val ≤ (k : ℝ)+1) :
    (stableLevyM1NormalizedPolygon w q hq).val s = (∑ i ∈ Finset.range k,w i)+(q*s.val-k)*w k := by
  apply ProSto.Brownian.donskerPolygonal_on_grid_interval
  · exact hlo
  · exact hhi

theorem stableLevyM1NormalizedPolygon_affine_cells (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (t : StableLevyJ1Time) (htK : t ∈ stableLevyM1RegularCutSet q hq) (ht : 0 < t) (θ : StableLevyJ1Time) :
    (stableLevyM1NormalizedPolygon w q hq).val
      (stableLevyM1UnitSegment (stableLevyM1StrictCutFloor (stableLevyM1RegularCutSet q hq)
        (stableLevyM1RegularCutSet_zero q hq) t ht) t θ) =
      (1-θ.val)*(stableLevyM1NormalizedPolygon w q hq).val
        (stableLevyM1StrictCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t ht)+
      θ.val*(stableLevyM1NormalizedPolygon w q hq).val t := by
  let a := stableLevyM1StrictCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t ht
  obtain ⟨j,hj,hcell⟩ := stableLevyM1Regular_predecessor_cell q hq t ht
  have he : q*a.val = j.val := by
    change q*(stableLevyM1StrictCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t ht).val = j.val
    rw [← hj]
    exact stableLevyM1RegularTick_mul q hq j
  have hlow : (j.val : ℝ) ≤ q*t.val := by
    have ha : a.val < t.val := (stableLevyM1StrictCutFloor_mem _ _ t ht).2
    nlinarith
  have hθ0 : 0 ≤ θ.val := θ.property.1
  have hθ1 : θ.val ≤ 1 := θ.property.2
  have hSegLo : (j.val : ℝ) ≤ q*(stableLevyM1UnitSegment a t θ).val := by
    change (j.val : ℝ) ≤ q*((1-θ.val)*a.val+θ.val*t.val)
    nlinarith
  have hSegHi : q*(stableLevyM1UnitSegment a t θ).val ≤ (j.val : ℝ)+1 := by
    change q*((1-θ.val)*a.val+θ.val*t.val) ≤ (j.val : ℝ)+1
    nlinarith
  rw [stableLevyM1NormalizedPolygon_on_cell w q hq j.val _ hSegLo hSegHi,
    stableLevyM1NormalizedPolygon_on_cell w q hq j.val a he.ge (by linarith),
    stableLevyM1NormalizedPolygon_on_cell w q hq j.val t hlow hcell]
  change _ = _
  dsimp only [stableLevyM1UnitSegment]
  ring

end ProSto.Basics
