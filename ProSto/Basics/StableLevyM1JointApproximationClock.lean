import ProSto.Basics.StableLevyM1ApproximationClockParametrization

/-! An actual shared knot clock for two arbitrary cadlag paths. Its
positive knots are enumerated from their derived countable finite-cut
approximations, without any simultaneous-parametrization assumption. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1_clock_for_countable_knots (S : Set StableLevyJ1Time)
    (hc : S.Countable) (hn : S.Nonempty) (hpos : ∀ t ∈ S,0 < t) :
    ∃ u : ℕ → ℝ≥0,(∀ j,0 < u j) ∧ (∀ j,u j ≤ 1) ∧
      ∀ t ∈ S,∃ j,u j = stableLevyM1UnitNNReal t := by
  obtain ⟨v,hv⟩ := hc.exists_eq_range hn
  refine ⟨fun j => stableLevyM1UnitNNReal (v j),?_,?_,?_⟩
  · intro j
    exact hpos (v j) (hv ▸ mem_range_self j)
  · intro j
    exact (v j).property.2
  · intro t ht
    rw [hv] at ht
    obtain ⟨j,hj⟩ := ht
    exact ⟨j,congrArg stableLevyM1UnitNNReal hj⟩

theorem StableLevyM1ApproximationData.successor_mem_knots {x : StableLevyJ1Path}
    (d : StableLevyM1ApproximationData x) (n : ℕ) (i : Fin (stableLevyFiniteCutCount (d.cuts n))) :
    stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ ∈ d.knots := by
  refine ⟨mem_iUnion.mpr ⟨n,(stableLevyFiniteCutOrder (d.cuts n) (d.zero_mem n) i.succ).property⟩,?_⟩
  exact (stableLevyM1FiniteCut_successor_pos _ _ i).ne'

theorem stableLevyM1_joint_approximation_clock {x y : StableLevyJ1Path}
    (d : StableLevyM1ApproximationData x) (e : StableLevyM1ApproximationData y) :
    ∃ u : ℕ → ℝ≥0,(∀ j,0 < u j) ∧ (∀ j,u j ≤ 1) ∧
      (∀ n (i : Fin (stableLevyFiniteCutCount (d.cuts n))),
        ∃ j,u j = stableLevyM1UnitNNReal (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ)) ∧
      (∀ n (i : Fin (stableLevyFiniteCutCount (e.cuts n))),
        ∃ j,u j = stableLevyM1UnitNNReal (stableLevyFiniteCutTime (e.cuts n) (e.zero_mem n) i.succ)) := by
  have hd : d.knots.Countable := (Set.countable_iUnion (fun n => (d.cuts n).countable_toSet)).mono sdiff_subset
  have he : e.knots.Countable := (Set.countable_iUnion (fun n => (e.cuts n).countable_toSet)).mono sdiff_subset
  have hn : (d.knots ∪ e.knots).Nonempty :=
    ⟨1,Or.inl ⟨mem_iUnion.mpr ⟨0,d.one_mem 0⟩,by norm_num⟩⟩
  have hp (t : StableLevyJ1Time) (ht : t ∈ d.knots ∪ e.knots) : 0 < t := by
    have hne : t ≠ 0 := by
      rcases ht with h | h
      · exact h.2
      · exact h.2
    exact lt_of_le_of_ne bot_le hne.symm
  obtain ⟨u,hu0,hu1,hcover⟩ := stableLevyM1_clock_for_countable_knots _ (hd.union he) hn hp
  exact ⟨u,hu0,hu1,(fun n i => hcover _ (Or.inl (d.successor_mem_knots n i))),
    (fun n i => hcover _ (Or.inr (e.successor_mem_knots n i)))⟩

end ProSto.Basics
