import ProSto.Basics.StableLevyM1OriginalStepFiniteHorizonLimit

/-! The actual continuous nondecreasing polygonal time coordinate on a
finite cut grid. Its displacement from the step graph clock is bounded
by the actual floor-grid mesh, independently of the jump magnitudes. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyM1CutKnots (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) :
    Fin (stableLevyFiniteCutCount K) → StableLevyJ1Time := fun i => stableLevyFiniteCutTime K h0 i.succ

def stableLevyM1CutTimeMarks (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (i : Fin (stableLevyFiniteCutCount K)) : ℝ :=
  (stableLevyFiniteCutTime K h0 i.succ).val-(stableLevyFiniteCutTime K h0 i.castSucc).val

def stableLevyM1CutTimePath (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) : StableLevyJ1Path :=
  stableLevyM1FinitePath 0 (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0)

theorem stableLevyM1CutTimePath_apply (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (t : StableLevyJ1Time) :
    (stableLevyM1CutTimePath K h0).val t = (stableLevyFiniteCutFloor K h0 t).val :=
  (stableLevyFiniteStep_jump_representation K h0 Subtype.val t).symm

def stableLevyM1FinitePolygonTimeValue (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (s : StableLevyJ1Time) : ℝ :=
  stableLevyM1FiniteGraphCurveValue u 0 (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0) s

theorem stableLevyM1FinitePolygonTimeValue_continuous (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (u : ℕ → ℝ≥0) :
    Continuous (stableLevyM1FinitePolygonTimeValue K h0 u) := stableLevyM1FiniteGraphCurveValue_continuous u _ _ _

theorem stableLevyM1FinitePolygonTimeValue_mem (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i))
    (s : StableLevyJ1Time) : stableLevyM1FinitePolygonTimeValue K h0 u s ∈ Icc (0 : ℝ) 1 := by
  have he := stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 0
    (stableLevyM1CutKnots K h0) (stableLevyM1CutTimeMarks K h0) (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) hcover s
  let t := stableLevyM1GraphClock u s
  let θ := stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal t) s
  have hcur : (stableLevyM1CutTimePath K h0).val t ∈ Icc (0 : ℝ) 1 := by
    rw [stableLevyM1CutTimePath_apply]
    exact (stableLevyFiniteCutFloor K h0 t).property
  have hleft : stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) t ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_mapClusterPt (mapClusterPt_leftLim (stableLevyM1CutTimePath K h0).val t)
      (Eventually.of_forall (fun a => by rw [stableLevyM1CutTimePath_apply];exact (stableLevyFiniteCutFloor K h0 a).property))
  have hg := (stableLevyM1GraphFiberPoint (stableLevyM1CutTimePath K h0) t θ).property
  change min (stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) t) ((stableLevyM1CutTimePath K h0).val t) ≤
    (stableLevyM1GraphFiberPoint (stableLevyM1CutTimePath K h0) t θ).val.2 ∧
    (stableLevyM1GraphFiberPoint (stableLevyM1CutTimePath K h0) t θ).val.2 ≤
      max (stableLevyM1LeftValue (stableLevyM1CutTimePath K h0) t) ((stableLevyM1CutTimePath K h0).val t) at hg
  change stableLevyM1FiniteGraphCurveValue _ _ _ _ _ ∈ Icc (0 : ℝ) 1
  rw [he]
  exact ⟨(le_min hleft.1 hcur.1).trans hg.1,hg.2.trans (max_le hleft.2 hcur.2)⟩

def stableLevyM1FinitePolygonTime (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i))
    (s : StableLevyJ1Time) : StableLevyJ1Time :=
  ⟨stableLevyM1FinitePolygonTimeValue K h0 u s,stableLevyM1FinitePolygonTimeValue_mem K h0 u hu0 hu1 hcover s⟩

theorem stableLevyM1FinitePolygonTime_continuous (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    Continuous (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover) :=
  (stableLevyM1FinitePolygonTimeValue_continuous K h0 u).subtype_mk _

theorem stableLevyM1FinitePolygonTime_mono (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    Monotone (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover) := by
  intro s t hst
  change 0+∑ i,stableLevyM1CutTimeMarks K h0 i*(stableLevyM1GraphClockRamp u _ s).val ≤
    0+∑ i,stableLevyM1CutTimeMarks K h0 i*(stableLevyM1GraphClockRamp u _ t).val
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i hi
  have hn : 0 ≤ stableLevyM1CutTimeMarks K h0 i := by
    apply sub_nonneg.mpr
    exact (stableLevyFiniteCutOrder K h0).monotone (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
  exact mul_le_mul_of_nonneg_left (show (stableLevyM1GraphClockRamp u _ s).val ≤ (stableLevyM1GraphClockRamp u _ t).val from
    stableLevyM1GraphClockRamp_mono u _ hst) hn

end ProSto.Basics
