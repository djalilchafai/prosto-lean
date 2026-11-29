import ProSto.Basics.StableLevyLocalJ1StoppedJumpRepresentation
import ProSto.Basics.StableLevyLocalJ1FiniteJumpConvergence
import ProSto.Basics.StableLevyFiniteStepJumpRepresentation
import ProSto.Basics.StableLevyJ1TimeErrorCalculus

/-! Warping the actual finite-cut approximation moves its ordered jump
locations. After constant extension these paths converge in the integral
local metric, including a possible terminal jump. -/
open Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyLocalJ1WarpedFiniteStep (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) : StableLevyJ1Path :=
  stableLevyJ1AddConstant (f 0) (stableLevyJ1FiniteJumpPath
    (fun i : Fin (stableLevyFiniteCutCount K) => σ (stableLevyFiniteCutTime K h0 i.succ))
    (fun i => f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc)))

theorem stableLevyLocalJ1WarpedFiniteStep_val (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) :
    (stableLevyLocalJ1WarpedFiniteStep K h0 f σ).val t =
      f (stableLevyFiniteCutFloor K h0 (σ.symm t)) := by
  rw [stableLevyFiniteStep_jump_representation K h0 f (σ.symm t)]
  change f 0+∑ i : Fin (stableLevyFiniteCutCount K),
    (f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc))*
      stableLevyJ1CutJump (σ (stableLevyFiniteCutTime K h0 i.succ)) t = _
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have he : t < σ (stableLevyFiniteCutTime K h0 i.succ) ↔
      σ.symm t < stableLevyFiniteCutTime K h0 i.succ := by
    constructor
    · intro ht; simpa only [OrderIso.symm_apply_apply] using σ.symm.strictMono ht
    · intro ht; simpa only [OrderIso.apply_symm_apply] using σ.strictMono ht
  simp only [stableLevyJ1CutJump,he]

theorem stableLevyLocalJ1_clock_pointwise_tendsto
    (σ : ℕ → StableLevyJ1TimeChange)
    (hσ : Tendsto (fun n => stableLevyJ1TimeError (σ n)) atTop (𝓝 0))
    (u : StableLevyJ1Time) : Tendsto (fun n => σ n u) atTop (𝓝 u) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hσ).2 ε hε] with n hn
  exact (stableLevyJ1TimeError_eval (σ n) u).trans_lt hn

theorem stableLevyLocalJ1_stopped_warped_finite_step_tendsto
    (H : ℝ≥0) (hH : 0 < H) (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (σ : ℕ → StableLevyJ1TimeChange)
    (hσ : Tendsto (fun n => stableLevyJ1TimeError (σ n)) atTop (𝓝 0)) :
    Tendsto (fun n => stableLevyLocalJ1StoppedExtension H hH
      (stableLevyLocalJ1WarpedFiniteStep K h0 f (σ n))) atTop
      (𝓝 (stableLevyLocalJ1StoppedExtension H hH
        (stableLevyLocalJ1WarpedFiniteStep K h0 f (OrderIso.refl _)))) := by
  let u := fun i : Fin (stableLevyFiniteCutCount K) => stableLevyFiniteCutTime K h0 i.succ
  let z := fun i : Fin (stableLevyFiniteCutCount K) =>
    f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc)
  have hu : StrictMono u := by
    intro i j hij
    exact (stableLevyFiniteCutOrder K h0).strictMono (show i.succ < j.succ from Nat.succ_lt_succ hij)
  have hu0 (i : Fin (stableLevyFiniteCutCount K)) : 0 < u i := by
    rw [← stableLevyFiniteCutTime_zero K h0]
    exact (stableLevyFiniteCutOrder K h0).strictMono (show (0 : Fin (stableLevyFiniteCutCount K+1)) < i.succ from Nat.zero_lt_succ _)
  let q : StableLevyJ1Time → ℝ≥0 := fun t => ⟨t.val,t.property.1⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  have hr : StrictMono (fun i => H*q (u i)) := by
    intro i j hij
    apply mul_lt_mul_of_pos_left _ hH
    change (u i).val < (u j).val
    exact hu hij
  have hr0 (i : Fin (stableLevyFiniteCutCount K)) : 0 < H*q (u i) := by
    apply mul_pos hH
    change (0 : ℝ) < (u i).val
    exact hu0 i
  have hs (i : Fin (stableLevyFiniteCutCount K)) :
      Tendsto (fun n => H*q (σ n (u i))) atTop (𝓝 (H*q (u i))) := by
    exact (hq.continuousAt.tendsto.comp
      (stableLevyLocalJ1_clock_pointwise_tendsto σ hσ (u i))).const_mul H
  have hh := stableLevyLocalJ1FiniteJumpPath_tendsto (stableLevyFiniteCutCount K)
    (fun _ => f 0) (f 0) (fun i => H*q (u i)) z
    (fun n i => H*q (σ n (u i))) (fun _ => z)
    tendsto_const_nhds hr hr0 hs (fun _ => tendsto_const_nhds)
  simpa only [stableLevyLocalJ1WarpedFiniteStep,stableLevyLocalJ1_stopped_finite_jump_representation,
    OrderIso.refl_apply,u,z,q] using hh

end ProSto.Basics
