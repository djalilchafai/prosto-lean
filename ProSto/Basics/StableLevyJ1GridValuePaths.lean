import ProSto.Basics.StableLevyJ1GridStepPaths
import ProSto.Basics.StableLevyJ1BoundaryJumpContinuity
import ProSto.Basics.StableLevyJ1ConstantAddition
import ProSto.Basics.StableLevyFiniteCumulativeVectors
import Mathlib.Topology.Sequences

/-! Actual fixed-grid paths are continuous functions of their finite
value vectors. Endpoint values and finite-grid indexing are exact. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyJ1GridIndex (n : ℕ) (t : StableLevyJ1Time) : Fin (n+2) :=
  ⟨Nat.floor (((n : ℝ)+1)*(t : ℝ)),by
    have hh := (Nat.floor_le (mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity) t.property.1)).trans
      (mul_le_of_le_one_right (show 0 ≤ (n : ℝ)+1 by positivity) t.property.2)
    have hj : Nat.floor (((n : ℝ)+1)*(t : ℝ)) ≤ n+1 := by exact_mod_cast hh
    omega⟩

def stableLevyJ1GridJumpTimes (n : ℕ) (i : Fin (n+1)) : StableLevyJ1Time := stableLevyJ1UniformGridPoint n i.succ

theorem stableLevyJ1GridJumpTimes_strictMono (n : ℕ) : StrictMono (stableLevyJ1GridJumpTimes n) := by
  intro i j hij
  change (((i.val+1 : ℕ) : ℝ)/((n : ℝ)+1)) < (((j.val+1 : ℕ) : ℝ)/((n : ℝ)+1))
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast Nat.succ_lt_succ hij

theorem stableLevyJ1GridJumpTimes_pos (n : ℕ) (i : Fin (n+1)) : 0 < stableLevyJ1GridJumpTimes n i := by
  change (0 : ℝ) < (((i.val+1 : ℕ) : ℝ)/((n : ℝ)+1))
  positivity

def stableLevyJ1GridValuePath (n : ℕ) (v : Fin (n+2) → ℝ) : StableLevyJ1Path :=
  stableLevyJ1AddConstant (v 0) (stableLevyJ1FiniteJumpPath (stableLevyJ1GridJumpTimes n) (fun i => v i.succ-v i.castSucc))

theorem stableLevyJ1GridValuePath_apply (n : ℕ) (v : Fin (n+2) → ℝ) (t : StableLevyJ1Time) :
    (stableLevyJ1GridValuePath n v).val t = v (stableLevyJ1GridIndex n t) := by
  let q := stableLevyJ1GridIndex n t
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  have hnonneg : 0 ≤ M*(t : ℝ) := mul_nonneg hM.le t.property.1
  have hcut (i : Fin (n+1)) : stableLevyJ1CutJump (stableLevyJ1GridJumpTimes n i) t = if i.val < q.val then 1 else 0 := by
    have he : stableLevyJ1GridJumpTimes n i ≤ t ↔ i.val < q.val := by
      change (((i.val+1 : ℕ) : ℝ)/M) ≤ (t : ℝ) ↔ i.val < Nat.floor (M*(t : ℝ))
      constructor
      · intro h
        have hr : ((i.val+1 : ℕ) : ℝ) ≤ M*(t : ℝ) := by nlinarith [(div_le_iff₀ hM).mp h]
        have hn := (Nat.le_floor_iff hnonneg).mpr hr
        omega
      · intro h
        have hn : i.val+1 ≤ Nat.floor (M*(t : ℝ)) := by omega
        have hr := (Nat.le_floor_iff hnonneg).mp hn
        exact (div_le_iff₀ hM).mpr (by nlinarith)
    by_cases hi : i.val < q.val
    · simp only [stableLevyJ1CutJump,ite_eq_right (not_lt.mpr (he.mpr hi)),ite_eq_left hi]
    · have hlt : t < stableLevyJ1GridJumpTimes n i := not_le.mp (fun h => hi (he.mp h))
      simp only [stableLevyJ1CutJump,ite_eq_left hlt,ite_eq_right hi]
  have hsum : (∑ i : Fin (n+1),(v i.succ-v i.castSucc)*stableLevyJ1CutJump (stableLevyJ1GridJumpTimes n i) t) =
      stableLevyCumulativeVector (fun i => v i.succ-v i.castSucc) q := by
    simp_rw [hcut]
    unfold stableLevyCumulativeVector stableLevyCumulativeIndices
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  change v 0+(∑ i : Fin (n+1),(v i.succ-v i.castSucc)*stableLevyJ1CutJump (stableLevyJ1GridJumpTimes n i) t) = v q
  rw [hsum,stableLevyCumulativeVector_telescope v q]
  ring

theorem stableLevyJ1GridStep_eq_value_path (n : ℕ) (f : StableLevyJ1Time → ℝ) :
    stableLevyJ1GridStepPath n f = stableLevyJ1GridValuePath n (fun j => f (stableLevyJ1UniformGridPoint n j)) := by
  apply StableLevyJ1Path.ext
  funext t
  rw [stableLevyJ1GridValuePath_apply]
  rfl

theorem stableLevyJ1GridValuePath_continuous (n : ℕ) : Continuous (stableLevyJ1GridValuePath n) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro w hw
  have hz (i : Fin (n+1)) : Tendsto (fun k => w k i.succ-w k i.castSucc) atTop (𝓝 (v i.succ-v i.castSucc)) :=
    ((continuous_apply i.succ).continuousAt.tendsto.comp hw).sub ((continuous_apply i.castSucc).continuousAt.tendsto.comp hw)
  have hh := stableLevyJ1FiniteJumpPath_boundary_tendsto (n+1) (stableLevyJ1GridJumpTimes n)
    (fun i => v i.succ-v i.castSucc) (fun _ => stableLevyJ1GridJumpTimes n) (fun k i => w k i.succ-w k i.castSucc)
    (stableLevyJ1GridJumpTimes_strictMono n) (stableLevyJ1GridJumpTimes_pos n)
    (Eventually.of_forall (fun _ _ => Iff.rfl)) (fun _ => tendsto_const_nhds) hz
  exact stableLevyJ1AddConstant_tendsto (fun k => w k 0) (v 0) _ _
    ((continuous_apply 0).continuousAt.tendsto.comp hw) hh

end ProSto.Basics
