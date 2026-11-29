import ProSto.Basics.StableLevyM1GraphOrderTopology

/-! Compactness and the oriented graph order derive finite graph cuts
separating every pair whose actual coordinate distance is at least ε.
This is an ordered approximation, not an unordered Hausdorff substitute. -/
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem StableLevyM1Parametrization.finite_order_net {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (StableLevyM1CompletedGraph x),
      (∀ z ∈ S,p.curve 0 < z ∧ z < p.curve 1) ∧
      ∀ q r : StableLevyM1CompletedGraph x,ε ≤ dist q.val r.val →
        ∃ z ∈ S,(q < z ∧ z < r) ∨ (r < z ∧ z < q) := by
  classical
  let G := StableLevyM1CompletedGraph x
  let C := Ioo (p.curve 0) (p.curve 1)
  let B : Set (G×G) := {a | ε ≤ dist a.1.val a.2.val}
  let U : C → Set (G×G) := fun z => {a | (a.1 < z.val ∧ z.val < a.2) ∨ (a.2 < z.val ∧ z.val < a.1)}
  have hB : IsCompact B := (isClosed_le continuous_const
    ((stableLevyM1Graph_val_continuous x).comp continuous_fst |>.dist
      ((stableLevyM1Graph_val_continuous x).comp continuous_snd))).isCompact
  have hU (z : C) : IsOpen (U z) :=
    ((isOpen_Iio.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)).union
      ((isOpen_Iio.preimage continuous_snd).inter (isOpen_Ioi.preimage continuous_fst))
  have hcover : B ⊆ ⋃ z : C,U z := by
    intro a ha
    have hne : a.1 ≠ a.2 := by
      intro he
      change ε ≤ dist a.1.val a.2.val at ha
      rw [he,dist_self] at ha
      exact not_le_of_gt hε ha
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨z,haz,hza⟩ := exists_between hlt
      have hc : z ∈ C := ⟨(p.initial_le _).trans_lt haz,hza.trans_le (p.le_terminal _)⟩
      exact mem_iUnion.mpr ⟨⟨z,hc⟩,Or.inl ⟨haz,hza⟩⟩
    · obtain ⟨z,haz,hza⟩ := exists_between hlt
      have hc : z ∈ C := ⟨(p.initial_le _).trans_lt haz,hza.trans_le (p.le_terminal _)⟩
      exact mem_iUnion.mpr ⟨⟨z,hc⟩,Or.inr ⟨haz,hza⟩⟩
  obtain ⟨R,hR⟩ := hB.elim_finite_subcover U hU hcover
  refine ⟨R.image Subtype.val,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact w.property
  · intro q r hqr
    obtain ⟨z,hz,hpair⟩ := mem_iUnion₂.mp (hR (show (q,r) ∈ B from hqr))
    exact ⟨z.val,Finset.mem_image.mpr ⟨z,hz,rfl⟩,hpair⟩

end ProSto.Basics
