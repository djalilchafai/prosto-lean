import ProSto.Basics.StableLevyM1UniformDistanceBound

/-! Increasing homeomorphic time changes transport the actual ordered
completed graph, including its left values and terminal segment. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1TimeChange_tendsto_left (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) :
    Tendsto σ (𝓝[<] t) (𝓝[<] σ t) :=
  tendsto_nhdsWithin_iff.mpr ⟨σ.continuous.continuousWithinAt.tendsto,by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact σ.strictMono hs⟩

theorem stableLevyM1TimeChange_tendsto_right (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) :
    Tendsto σ (𝓝[>] t) (𝓝[>] σ t) :=
  tendsto_nhdsWithin_iff.mpr ⟨σ.continuous.continuousWithinAt.tendsto,by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact σ.strictMono hs⟩

def stableLevyM1TimeWarp (x : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) : StableLevyJ1Path :=
  ⟨x.val ∘ σ,⟨fun t => (x.cadlag.isRightContinuous (σ t)).tendsto.comp (stableLevyM1TimeChange_tendsto_right σ t),
    fun t => by
      obtain ⟨c,hc⟩ := x.cadlag.tendsto_nhdsLT (σ t)
      exact ⟨c,hc.comp (stableLevyM1TimeChange_tendsto_left σ t)⟩⟩⟩

theorem stableLevyM1TimeWarp_left_value (x : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) :
    stableLevyM1LeftValue (stableLevyM1TimeWarp x σ) t = stableLevyM1LeftValue x (σ t) := by
  by_cases ht : t = 0
  · subst t
    have hσ : σ (0 : StableLevyJ1Time) = 0 := σ.map_bot
    rw [stableLevyM1LeftValue_zero,hσ,stableLevyM1LeftValue_zero]
    change x.val (σ 0) = x.val 0
    rw [hσ]
  · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,lt_of_le_of_ne bot_le (fun he => ht he.symm)⟩
    exact leftLim_eq_of_tendsto ((x.cadlag.tendsto_nhdsLT_leftLim (σ t)).comp (stableLevyM1TimeChange_tendsto_left σ t))

def stableLevyM1GraphTimeWarp (x : StableLevyJ1Path) (σ : StableLevyJ1TimeChange)
    (q : StableLevyM1CompletedGraph (stableLevyM1TimeWarp x σ)) : StableLevyM1CompletedGraph x :=
  ⟨(σ q.val.1,q.val.2),by
    have hh := q.property
    change min (stableLevyM1LeftValue (stableLevyM1TimeWarp x σ) q.val.1)
      ((stableLevyM1TimeWarp x σ).val q.val.1) ≤ q.val.2 ∧ q.val.2 ≤
      max (stableLevyM1LeftValue (stableLevyM1TimeWarp x σ) q.val.1) ((stableLevyM1TimeWarp x σ).val q.val.1) at hh
    rw [stableLevyM1TimeWarp_left_value] at hh
    exact hh⟩

theorem stableLevyM1GraphTimeWarp_mono (x : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) :
    Monotone (stableLevyM1GraphTimeWarp x σ) := by
  intro q r hqr
  rcases (stableLevyM1Graph_le_iff _ q r).mp hqr with ht | ⟨ht,hv⟩
  · exact (stableLevyM1Graph_le_iff x _ _).mpr (Or.inl (σ.strictMono ht))
  · apply (stableLevyM1Graph_le_iff x _ _).mpr
    right
    refine ⟨congrArg σ ht,?_⟩
    change stableLevyM1GraphOrientation x (σ q.val.1) q.val.2 ≤ stableLevyM1GraphOrientation x (σ r.val.1) r.val.2
    unfold stableLevyM1GraphOrientation at hv ⊢
    rw [stableLevyM1TimeWarp_left_value,stableLevyM1TimeWarp_left_value] at hv
    exact hv

theorem stableLevyM1GraphTimeWarp_surjective (x : StableLevyJ1Path) (σ : StableLevyJ1TimeChange) :
    Surjective (stableLevyM1GraphTimeWarp x σ) := by
  intro q
  let r : StableLevyM1CompletedGraph (stableLevyM1TimeWarp x σ) := ⟨(σ.symm q.val.1,q.val.2),by
    change min (stableLevyM1LeftValue (stableLevyM1TimeWarp x σ) (σ.symm q.val.1))
      (x.val (σ (σ.symm q.val.1))) ≤ q.val.2 ∧ q.val.2 ≤
      max (stableLevyM1LeftValue (stableLevyM1TimeWarp x σ) (σ.symm q.val.1)) (x.val (σ (σ.symm q.val.1)))
    rw [stableLevyM1TimeWarp_left_value,OrderIso.apply_symm_apply]
    exact q.property⟩
  refine ⟨r,?_⟩
  apply StableLevyM1CompletedGraph.ext
  change (σ (σ.symm q.val.1),q.val.2) = q.val
  rw [OrderIso.apply_symm_apply]

end ProSto.Basics
