import ProSto.Basics.StableLevyM1GeneralGraphCurve
import ProSto.Basics.StableLevyFiniteStepJumpRepresentation
import Mathlib.Data.Set.Countable

/-! Actual finite-cut approximations of each cadlag path, and a countable
common knot clock covering every positive successor cut. The approximation
bound and knot enumeration are derived, never supplied as target contracts. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1FiniteCut_successor_pos (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (i : Fin (stableLevyFiniteCutCount K)) : 0 < stableLevyFiniteCutTime K h0 i.succ := by
  rw [← stableLevyFiniteCutTime_zero K h0]
  exact (stableLevyFiniteCutOrder K h0).strictMono
    (show (0 : Fin (stableLevyFiniteCutCount K+1)) < i.succ from Nat.zero_lt_succ _)

structure StableLevyM1ApproximationData (x : StableLevyJ1Path) where
  cuts : ℕ → Finset StableLevyJ1Time
  zero_mem : ∀ n,0 ∈ cuts n
  one_mem : ∀ n,1 ∈ cuts n
  bound : ∀ n t,dist (x.val (stableLevyFiniteCutFloor (cuts n) (zero_mem n) t)) (x.val t) ≤ 1/((n : ℝ)+1)

theorem stableLevyM1ApproximationData_nonempty (x : StableLevyJ1Path) : Nonempty (StableLevyM1ApproximationData x) := by
  have hh (n : ℕ) := stableLevyCadlag_finite_step_uniform_approximation x.val x.cadlag
    (1/((n : ℝ)+1)) (by positivity)
  choose K h0 h1 hb using hh
  exact ⟨⟨K,h0,h1,fun n t => (hb n t).le⟩⟩

def StableLevyM1ApproximationData.knots {x : StableLevyJ1Path} (d : StableLevyM1ApproximationData x) : Set StableLevyJ1Time :=
  (⋃ n : ℕ,↑(d.cuts n))\{0}

theorem StableLevyM1ApproximationData.clock_exists {x : StableLevyJ1Path} (d : StableLevyM1ApproximationData x) :
    ∃ u : ℕ → ℝ≥0,(∀ j,0 < u j) ∧ (∀ j,u j ≤ 1) ∧
      ∀ n (i : Fin (stableLevyFiniteCutCount (d.cuts n))),
        ∃ j,u j = stableLevyM1UnitNNReal (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ) := by
  have hc : d.knots.Countable := (Set.countable_iUnion (fun n => (d.cuts n).countable_toSet)).mono sdiff_subset
  have hn : d.knots.Nonempty := ⟨1,⟨mem_iUnion.mpr ⟨0,d.one_mem 0⟩,by norm_num⟩⟩
  obtain ⟨v,hv⟩ := hc.exists_eq_range hn
  refine ⟨fun j => stableLevyM1UnitNNReal (v j),?_,?_,?_⟩
  · intro j
    have hj : v j ∈ d.knots := hv ▸ mem_range_self j
    have hne : v j ≠ 0 := hj.2
    exact lt_of_le_of_ne bot_le (by intro he;apply hne;apply Subtype.ext;exact congrArg NNReal.toReal he.symm)
  · intro j
    exact (v j).property.2
  · intro n i
    have hm : stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ ∈ d.knots := by
      refine ⟨mem_iUnion.mpr ⟨n,(stableLevyFiniteCutOrder (d.cuts n) (d.zero_mem n) i.succ).property⟩,?_⟩
      exact (stableLevyM1FiniteCut_successor_pos _ _ i).ne'
    rw [hv] at hm
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,congrArg stableLevyM1UnitNNReal hj⟩

end ProSto.Basics
