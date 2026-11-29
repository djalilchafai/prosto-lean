import ProSto.Basics.StableLevyM1FinitePolygonIdentity

/-! Genuine deterministic M1 comparison of an ordinary finite-grid
continuous polygon and its actual floor-step path. The source affine
segments and actual grid mesh derive an ordered graph coupling; no
bound on values or jump sizes is imposed. -/
open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1GraphCurrent_mono (y : StableLevyJ1Path) : Monotone (stableLevyM1GraphCurrent y) := by
  intro s t hst
  rcases lt_or_eq_of_le hst with h | h
  · exact (stableLevyM1Graph_le_iff _ _ _).mpr (Or.inl h)
  · rw [h]

theorem stableLevyM1GraphCurrent_surjective (y : StableLevyJ1Path) (hy : Continuous y.val) :
    Surjective (stableLevyM1GraphCurrent y) := by
  intro q
  refine ⟨q.val.1,?_⟩
  apply StableLevyM1CompletedGraph.ext
  apply Prod.ext (show (stableLevyM1GraphCurrent y q.val.1).val.1 = q.val.1 from rfl)
  have hleft : stableLevyM1LeftValue y q.val.1 = y.val q.val.1 := hy.continuousWithinAt.leftLim_eq
  have hh := q.property
  change min (stableLevyM1LeftValue y q.val.1) (y.val q.val.1) ≤ q.val.2 ∧
    q.val.2 ≤ max (stableLevyM1LeftValue y q.val.1) (y.val q.val.1) at hh
  rw [hleft,min_self,max_self] at hh
  exact le_antisymm hh.1 hh.2

def stableLevyM1FinitePolygonParametrization (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (h1 : 1 ∈ K)
    (y : StableLevyJ1Path) (hy : Continuous y.val)
    (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ i : Fin (stableLevyFiniteCutCount K),∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i)) :
    StableLevyM1Parametrization y where
  curve s := stableLevyM1GraphCurrent y (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s)
  continuous := (stableLevyM1FinitePolygonTime_continuous K h0 u hu0 hu1 hcover).prodMk
    (hy.comp (stableLevyM1FinitePolygonTime_continuous K h0 u hu0 hu1 hcover))
  monotone := (stableLevyM1GraphCurrent_mono y).comp (stableLevyM1FinitePolygonTime_mono K h0 u hu0 hu1 hcover)
  surjective := (stableLevyM1GraphCurrent_surjective y hy).comp (stableLevyM1FinitePolygonTime_surjective K h0 h1 u hu0 hu1 hcover)

theorem stableLevyM1_finite_polygon_step_bound
    (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (h1 : 1 ∈ K) (y : StableLevyJ1Path) (hy : Continuous y.val)
    (hlinear : ∀ t ∈ K,∀ ht : 0 < t,∀ θ : StableLevyJ1Time,
      y.val (stableLevyM1UnitSegment (stableLevyM1StrictCutFloor K h0 t ht) t θ) =
        (1-θ.val)*y.val (stableLevyM1StrictCutFloor K h0 t ht)+θ.val*y.val t)
    (δ : ℝ) (hmesh : ∀ t : StableLevyJ1Time,dist (stableLevyFiniteCutFloor K h0 t).val t.val ≤ δ) :
    stableLevyM1EDist (stableLevyM1FiniteCutPath K h0 y.val) y ≤ ENNReal.ofReal δ := by
  let S : Set StableLevyJ1Time := (↑K : Set StableLevyJ1Time)\{0}
  have hc : S.Countable := K.countable_toSet.mono sdiff_subset
  have hn : S.Nonempty := ⟨1,h1,by norm_num⟩
  have hp (t : StableLevyJ1Time) (ht : t ∈ S) : 0 < t :=
    lt_of_le_of_ne bot_le (fun he => ht.2 he.symm)
  obtain ⟨u,hu0,hu1,hcoverAll⟩ := stableLevyM1_clock_for_countable_knots S hc hn hp
  have hcover (i : Fin (stableLevyFiniteCutCount K)) : ∃ j,u j = stableLevyM1UnitNNReal (stableLevyM1CutKnots K h0 i) := by
    apply hcoverAll
    exact ⟨(stableLevyFiniteCutOrder K h0 i.succ).property,(stableLevyM1FiniteCut_successor_pos K h0 i).ne'⟩
  let p := stableLevyM1FiniteParametrization u hu0 hu1 (y.val 0) (stableLevyM1CutKnots K h0)
    (fun i => y.val (stableLevyFiniteCutTime K h0 i.succ)-y.val (stableLevyFiniteCutTime K h0 i.castSucc))
    (fun i => stableLevyM1FiniteCut_successor_pos K h0 i) hcover
  let q := stableLevyM1FinitePolygonParametrization K h0 h1 y hy u hu0 hu1 hcover
  apply (stableLevyM1EDist_le_cost p q).trans
  apply iSup_le
  intro s
  rw [Prod.edist_eq]
  apply max_le
  · change edist (stableLevyM1GraphClock u s) (stableLevyM1FinitePolygonTime K h0 u hu0 hu1 hcover s) ≤ _
    rw [edist_dist,dist_comm]
    exact ENNReal.ofReal_le_ofReal (stableLevyM1FinitePolygonTime_mesh_bound K h0 u hu0 hu1 hcover δ hmesh s)
  · have he := stableLevyM1FiniteGraphCurveValue_fiber_identity u hu0 hu1 (y.val 0) (stableLevyM1CutKnots K h0)
      (fun i => y.val (stableLevyFiniteCutTime K h0 i.succ)-y.val (stableLevyFiniteCutTime K h0 i.castSucc))
      (fun i => stableLevyM1FiniteCut_successor_pos K h0 i) hcover s
    have hval := stableLevyM1FinitePolygonCurve_value_eq K h0 y hlinear u hu0 hu1 hcover s
    have hv : (p.curve s).val.2 = (q.curve s).val.2 := he.symm.trans hval.symm
    rw [hv,edist_self]
    exact bot_le

end ProSto.Basics
