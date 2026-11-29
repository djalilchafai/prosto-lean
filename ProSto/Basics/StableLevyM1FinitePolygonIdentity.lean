import ProSto.Basics.StableLevyM1FiniteStrictFloor

/-! Exact finite-grid polygonal reconstruction along the derived graph
clock, from ordinary affine interpolation between actual predecessor
cuts. The identity retains the initial and terminal grid conventions. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1UnitSegment (a b θ : StableLevyJ1Time) : StableLevyJ1Time :=
  ⟨(1-θ.val)*a.val+θ.val*b.val,by
    have hh := stableLevyM1_segment_bounds a.val b.val θ.val θ.property.1 θ.property.2
    exact ⟨(le_min a.property.1 b.property.1).trans hh.1,hh.2.trans (max_le a.property.2 b.property.2)⟩⟩

theorem stableLevyM1CutTimePath_left_value (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) :
    stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) t = (stableLevyM1StrictCutFloor K h0 t ht).val :=
  stableLevyM1FiniteCutPath_left_value K h0 Subtype.val t ht

theorem stableLevyM1FinitePolygonCurve_value_eq
    (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (y : StableLevyJ1Path)
    (hlinear : ∀ t ∈ K,∀ ht : 0 < t,∀ θ : StableLevyJ1Time,
      y.val (stableLevyM1UnitSegment (stableLevyM1StrictCutFloor K h0 t ht) t θ) =
        (1-θ.val)*y.val (stableLevyM1StrictCutFloor K h0 t ht)+θ.val*y.val t)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i))
    (s : StableLevyJ1Time) :
    y.val (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s) =
      stableLevyM1FiniteGraphCurveValue u (y.val 0) (stableLevyM1CutKnots K h0)
        (fun i => y.val (stableLevyFiniteCutTime K h0 i.succ)-y.val (stableLevyFiniteCutTime K h0 i.castSucc)) s := by
  let t := stableLevyM1GraphClock u s
  let θ := stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal t) s
  have heT : (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s).val =
      (1-θ.val)*stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) t+θ.val*(stableLevyM1CutTimePath K h0).val t :=
    stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 0 _ _
      (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover s
  have heY : stableLevyM1FiniteGraphCurveValue u (y.val 0) (stableLevyM1CutKnots K h0)
      (fun i => y.val (stableLevyFiniteCutTime K h0 i.succ)-y.val (stableLevyFiniteCutTime K h0 i.castSucc)) s =
      (1-θ.val)*stableLevyM1LeftValue (stableLevyM1FiniteCutPath K h0 y.val) t+
        θ.val*(stableLevyM1FiniteCutPath K h0 y.val).val t :=
    stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 _ _ _
      (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover s
  by_cases ht : t = 0
  · rw [ht,stableLevyM1LeftValue_zero,stableLevyM1CutTimePath_apply,stableLevyM1FiniteCutFloor_at_cut K h0 0 h0] at heT
    have hP : stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s = 0 := by
      apply Subtype.ext
      change (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s).val = (0 : ℝ)
      simpa using heT
    rw [hP,heY,ht,stableLevyM1LeftValue_zero,stableLevyM1FiniteCutPath_apply,stableLevyM1FiniteCutFloor_at_cut K h0 0 h0]
    ring
  · have htpos : 0 < t := lt_of_le_of_ne bot_le (fun he => ht he.symm)
    by_cases hcut : t ∈ K
    · rw [stableLevyM1CutTimePath_left_value K h0 t htpos,stableLevyM1CutTimePath_apply,
        stableLevyM1FiniteCutFloor_at_cut K h0 t hcut] at heT
      have hP : stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s =
          stableLevyM1UnitSegment (stableLevyM1StrictCutFloor K h0 t htpos) t θ := Subtype.ext heT
      rw [hP,heY,stableLevyM1FiniteCutPath_left_value K h0 y.val t htpos,
        stableLevyM1FiniteCutPath_apply,stableLevyM1FiniteCutFloor_at_cut K h0 t hcut]
      exact hlinear t hcut htpos θ
    · rw [stableLevyM1CutTimePath_left_value K h0 t htpos,stableLevyM1CutTimePath_apply,
        stableLevyM1StrictCutFloor_off_cut K h0 t htpos hcut] at heT
      have hP : stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s = stableLevyFiniteCutFloor K h0 t := by
        apply Subtype.ext
        change (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s).val = (stableLevyFiniteCutFloor K h0 t).val
        nlinarith [heT]
      rw [hP,heY,stableLevyM1FiniteCutPath_left_value K h0 y.val t htpos,
        stableLevyM1FiniteCutPath_apply,stableLevyM1StrictCutFloor_off_cut K h0 t htpos hcut]
      ring

end ProSto.Basics
