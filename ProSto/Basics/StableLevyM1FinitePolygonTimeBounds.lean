import ProSto.Basics.StableLevyM1FinitePolygonTime

/-! The polygonal clock has exact boundary values, is onto [0,1], and is
uniformly close to the actual step-graph clock at the actual grid mesh. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1GraphClock_zero (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) :
    stableLevyM1GraphClock u 0 = 0 := by
  apply (stableLevyM1GraphClock_fiber u hu0 hu1 0 0).mpr
  change stableLevyM1ClockMinus u 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ stableLevyM1ClockPlus u 0
  rw [stableLevyM1ClockMinus_zero,stableLevyM1ClockPlus_zero u hu0]
  exact ⟨le_rfl,le_rfl⟩

theorem stableLevyM1FinitePolygonTime_zero (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover 0 = 0 := by
  have he := stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 0
    (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0) (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover 0
  apply Subtype.ext
  change stableLevyM1FiniteGraphCurveValue u 0 _ _ 0 = (0 : ℝ)
  rw [he,stableLevyM1GraphClock_zero u hu0 hu1]
  let θ := stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal 0) 0
  change (1-θ.val)*stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) 0+
    θ.val*(stableLevyM1CutTimePath K h0).val 0 = (0 : ℝ)
  rw [stableLevyM1LeftValue_zero,stableLevyM1CutTimePath_apply]
  have hf : stableLevyFiniteCutFloor K h0 0 = 0 := le_antisymm (stableLevyFiniteCutFloor_mem K h0 0).2 bot_le
  rw [hf]
  norm_num

theorem stableLevyM1FinitePolygonTime_one (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (h1 : 1 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover 1 = 1 := by
  let p := stableLevyM1FiniteParametrization u hu0 hu1 0 (stableLevyM1CutKnots K h0)
    (stableLevyM1CutTimeMarks K h0) (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover
  have he := stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 0
    (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0) (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover 1
  have hp := congrArg (fun q : StableLevyM1CompletedGraph (stableLevyM1CutTimePath K h0) => q.val.2) p.terminal_value
  apply Subtype.ext
  change stableLevyM1FiniteGraphCurveValue u 0 _ _ 1 = (1 : ℝ)
  rw [he]
  change (p.curve 1).val.2 = 1
  rw [hp]
  change (stableLevyM1CutTimePath K h0).val 1 = 1
  rw [stableLevyM1CutTimePath_apply]
  have hf : stableLevyFiniteCutFloor K h0 1 = 1 := le_antisymm
    (stableLevyFiniteCutFloor_mem K h0 1).2 (stableLevyFiniteCutFloor_greatest K h0 1 1 h1 le_rfl)
  rw [hf]
  rfl

theorem stableLevyM1FinitePolygonTime_surjective (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (h1 : 1 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    Surjective (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover) := by
  intro t
  have hh := intermediate_value_univ (0 : StableLevyJ1Time) 1
    (stableLevyM1FinitePolygonTime_continuous K h0 u hu0 hu1 hcover)
  rw [stableLevyM1FinitePolygonTime_zero K h0 u hu0 hu1 hcover,
    stableLevyM1FinitePolygonTime_one K h0 h1 u hu0 hu1 hcover] at hh
  exact hh ⟨bot_le,t.property.2⟩

theorem stableLevyM1FinitePolygonTime_mesh_bound (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i))
    (δ : ℝ) (hmesh : ∀ t : StableLevyJ1Time,dist (stableLevyFiniteCutFloor K h0 t).val t.val ≤ δ)
    (s : StableLevyJ1Time) :
    dist (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s) (stableLevyM1GraphClock u s) ≤ δ := by
  let y : StableLevyJ1Path := ⟨Subtype.val,continuous_subtype_val.isCadlag⟩
  have hb (t : StableLevyJ1Time) : dist ((stableLevyM1CutTimePath K h0).val t) (y.val t) ≤ δ := by
    rw [stableLevyM1CutTimePath_apply]
    exact hmesh t
  let t := stableLevyM1GraphClock u s
  let θ := stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal t) s
  have hh := stableLevyM1GraphFiberPoint_dist_bound (stableLevyM1CutTimePath K h0) y δ hb t θ
  have hleft : stableLevyM1LeftValue y t = t.val := continuous_subtype_val.continuousWithinAt.leftLim_eq
  have hy : (stableLevyM1GraphFiberPoint y t θ).val.2 = t.val := by
    change (1-θ.val)*stableLevyM1LeftValue y t+θ.val*t.val = t.val
    rw [hleft]
    ring
  rw [hy] at hh
  have he := stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 0
    (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0) (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover s
  change dist (stableLevyM1FiniteGraphCurveValue u 0 _ _ s) t.val ≤ δ
  rw [he]
  exact hh

end ProSto.Basics
