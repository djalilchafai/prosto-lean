import ProSto.Basics.StableLevyFiniteStepJumpRepresentation
import ProSto.Basics.StableLevyJ1GridStepPaths
import ProSto.Basics.StableLevyJ1BoundaryJumpContinuity
import ProSto.Basics.StableLevyJ1ConstantAddition

/-! Actual fixed-grid sampling of each finite-step path converges in J1.
The jump times move to their actual grid ceilings, with the terminal jump
preserved. The initial value remains an explicit constant. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1FiniteStep_grid_tendsto (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) :
    Tendsto (fun n => stableLevyJ1GridStepPath n (fun t => f (stableLevyFiniteCutFloor K h0 t))) atTop
      (𝓝 (stableLevyFiniteStepPath K h0 f)) := by
  let k := stableLevyFiniteCutCount K
  let O := stableLevyFiniteCutOrder K h0
  let u : Fin k → StableLevyJ1Time := fun i => stableLevyFiniteCutTime K h0 i.succ
  let z : Fin k → ℝ := fun i => f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc)
  let v : ℕ → Fin k → StableLevyJ1Time := fun n i => stableLevyJ1GridCeil n (u i)
  have hu : StrictMono u := fun i j hij => O.strictMono (show i.succ < j.succ from by change i.val+1 < j.val+1;exact Nat.succ_lt_succ hij)
  have hup (i : Fin k) : 0 < u i := by
    have hh : stableLevyFiniteCutTime K h0 0 < u i := O.strictMono (show (0 : Fin (k+1)) < i.succ from by change 0 < i.val+1;omega)
    rwa [stableLevyFiniteCutTime_zero] at hh
  have hv (i : Fin k) : Tendsto (fun n => v n i) atTop (𝓝 (u i)) := stableLevyJ1GridCeil_tendsto _
  have hend : ∀ᶠ n in atTop,∀ i,u i = 1 ↔ v n i = 1 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : u i = 1
    · exact Eventually.of_forall (fun n => by simp only [v,hi,stableLevyJ1GridCeil_one])
    · have hlt : u i < 1 := lt_of_le_of_ne (u i).property.2 hi
      filter_upwards [(tendsto_order.mp (hv i)).2 1 hlt] with n hn
      constructor
      · intro hh;exact False.elim (hi hh)
      · intro hh;exact False.elim ((not_lt.mpr (le_of_eq hh.symm)) hn)
  have hconv := stableLevyJ1FiniteJumpPath_boundary_tendsto k u z v (fun _ => z) hu hup hend hv (fun _ => tendsto_const_nhds)
  have hrepr (t : StableLevyJ1Time) : f (stableLevyFiniteCutFloor K h0 t) = f 0+∑ i : Fin k,z i*stableLevyJ1CutJump (u i) t :=
    stableLevyFiniteStep_jump_representation K h0 f t
  have hy : stableLevyFiniteStepPath K h0 f = stableLevyJ1AddConstant (f 0) (stableLevyJ1FiniteJumpPath u z) := by
    apply StableLevyJ1Path.ext
    funext t
    exact hrepr t
  have hyn (n : ℕ) : stableLevyJ1GridStepPath n (fun t => f (stableLevyFiniteCutFloor K h0 t)) =
      stableLevyJ1AddConstant (f 0) (stableLevyJ1FiniteJumpPath (v n) z) := by
    apply StableLevyJ1Path.ext
    funext t
    change f (stableLevyFiniteCutFloor K h0 (stableLevyJ1GridFloor n t)) = f 0+∑ i : Fin k,z i*stableLevyJ1CutJump (v n i) t
    rw [hrepr]
    simp_rw [stableLevyJ1Grid_cut_identity]
    rfl
  have he : (fun n => stableLevyJ1GridStepPath n (fun t => f (stableLevyFiniteCutFloor K h0 t))) =
      fun n => stableLevyJ1AddConstant (f 0) (stableLevyJ1FiniteJumpPath (v n) z) := funext hyn
  rw [he,hy]
  exact stableLevyJ1AddConstant_tendsto (fun _ => f 0) (f 0) _ _ tendsto_const_nhds hconv

end ProSto.Basics
