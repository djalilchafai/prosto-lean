import ProSto.Basics.StableLevyJ1FiniteLeftNets
import ProSto.Basics.StableLevyJ1ExplicitJumpBoundary

/-! Actual finite-grid floor and ceiling clocks. Their exact cut identity
moves an interior jump to its next grid point and keeps the terminal jump
at one. The mesh tends to zero, including the initial grid level. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

private theorem stableLevyGridFloorIndex_bound (n : ℕ) (t : StableLevyJ1Time) :
    Nat.floor (((n : ℝ)+1)*(t : ℝ)) ≤ n+1 := by
  have h0 : 0 ≤ ((n : ℝ)+1)*(t : ℝ) := mul_nonneg (by positivity) t.property.1
  have hh := (Nat.floor_le h0).trans (mul_le_of_le_one_right (show 0 ≤ (n : ℝ)+1 by positivity) t.property.2)
  exact_mod_cast hh

private theorem stableLevyGridCeilIndex_bound (n : ℕ) (t : StableLevyJ1Time) :
    Nat.ceil (((n : ℝ)+1)*(t : ℝ)) ≤ n+1 := by
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_of_le_one_right (by positivity) t.property.2

def stableLevyJ1GridFloor (n : ℕ) (t : StableLevyJ1Time) : StableLevyJ1Time :=
  stableLevyJ1UniformGridPoint n ⟨Nat.floor (((n : ℝ)+1)*(t : ℝ)),Nat.lt_succ_of_le (stableLevyGridFloorIndex_bound n t)⟩

def stableLevyJ1GridCeil (n : ℕ) (t : StableLevyJ1Time) : StableLevyJ1Time :=
  stableLevyJ1UniformGridPoint n ⟨Nat.ceil (((n : ℝ)+1)*(t : ℝ)),Nat.lt_succ_of_le (stableLevyGridCeilIndex_bound n t)⟩

theorem stableLevyJ1GridFloor_bounds (n : ℕ) (t : StableLevyJ1Time) :
    stableLevyJ1GridFloor n t ≤ t ∧ dist (stableLevyJ1GridFloor n t) t < 1/((n : ℝ)+1) := by
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  have hfl := Nat.floor_le (mul_nonneg hM.le t.property.1)
  have hfu := Nat.lt_floor_add_one (M*(t : ℝ))
  have hlo : stableLevyJ1GridFloor n t ≤ t := by
    change (Nat.floor (M*(t : ℝ)) : ℝ)/M ≤ (t : ℝ)
    exact (div_le_iff₀ hM).mpr (by nlinarith)
  refine ⟨hlo,?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show ((stableLevyJ1GridFloor n t : StableLevyJ1Time) : ℝ) ≤ (t : ℝ) from hlo))]
  change -((Nat.floor (M*(t : ℝ)) : ℝ)/M-(t : ℝ)) < 1/M
  apply (lt_div_iff₀ hM).mpr
  have he : (-((Nat.floor (M*(t : ℝ)) : ℝ)/M-(t : ℝ)))*M = M*(t : ℝ)-(Nat.floor (M*(t : ℝ)) : ℝ) := by field_simp;ring
  rw [he]
  linarith

theorem stableLevyJ1GridCeil_bounds (n : ℕ) (t : StableLevyJ1Time) :
    t ≤ stableLevyJ1GridCeil n t ∧ dist (stableLevyJ1GridCeil n t) t < 1/((n : ℝ)+1) := by
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  have hcl := Nat.le_ceil (M*(t : ℝ))
  have hcu := Nat.ceil_lt_add_one (mul_nonneg hM.le t.property.1)
  have hlo : t ≤ stableLevyJ1GridCeil n t := by
    change (t : ℝ) ≤ (Nat.ceil (M*(t : ℝ)) : ℝ)/M
    exact (le_div_iff₀ hM).mpr (by nlinarith)
  refine ⟨hlo,?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ ((stableLevyJ1GridCeil n t : StableLevyJ1Time) : ℝ) from hlo))]
  change (Nat.ceil (M*(t : ℝ)) : ℝ)/M-(t : ℝ) < 1/M
  apply (lt_div_iff₀ hM).mpr
  have he : ((Nat.ceil (M*(t : ℝ)) : ℝ)/M-(t : ℝ))*M = (Nat.ceil (M*(t : ℝ)) : ℝ)-M*(t : ℝ) := by field_simp
  rw [he]
  linarith

theorem stableLevyJ1GridCeil_one (n : ℕ) : stableLevyJ1GridCeil n 1 = 1 :=
  le_antisymm (stableLevyJ1GridCeil n 1).property.2 (stableLevyJ1GridCeil_bounds n 1).1

theorem stableLevyJ1GridCeil_tendsto (t : StableLevyJ1Time) : Tendsto (fun n => stableLevyJ1GridCeil n t) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hr.eventually (eventually_lt_nhds hε)] with n hn
  exact (stableLevyJ1GridCeil_bounds n t).2.trans hn

theorem stableLevyJ1Grid_cut_identity (n : ℕ) (u t : StableLevyJ1Time) :
    stableLevyJ1CutJump u (stableLevyJ1GridFloor n t) = stableLevyJ1CutJump (stableLevyJ1GridCeil n u) t := by
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  have hnonneg : 0 ≤ M*(t : ℝ) := mul_nonneg hM.le t.property.1
  have he : u ≤ stableLevyJ1GridFloor n t ↔ stableLevyJ1GridCeil n u ≤ t := by
    change (u : ℝ) ≤ (Nat.floor (M*(t : ℝ)) : ℝ)/M ↔ (Nat.ceil (M*(u : ℝ)) : ℝ)/M ≤ (t : ℝ)
    rw [le_div_iff₀ hM,div_le_iff₀ hM]
    constructor
    · intro h
      have hn : Nat.ceil (M*(u : ℝ)) ≤ Nat.floor (M*(t : ℝ)) := Nat.ceil_le.mpr (by nlinarith)
      have hnR : (Nat.ceil (M*(u : ℝ)) : ℝ) ≤ (Nat.floor (M*(t : ℝ)) : ℝ) := by exact_mod_cast hn
      nlinarith [Nat.floor_le hnonneg]
    · intro h
      have hn : Nat.ceil (M*(u : ℝ)) ≤ Nat.floor (M*(t : ℝ)) := (Nat.le_floor_iff hnonneg).mpr (by nlinarith)
      have hnR : (Nat.ceil (M*(u : ℝ)) : ℝ) ≤ (Nat.floor (M*(t : ℝ)) : ℝ) := by exact_mod_cast hn
      nlinarith [Nat.le_ceil (M*(u : ℝ))]
  have he' : stableLevyJ1GridFloor n t < u ↔ t < stableLevyJ1GridCeil n u := by simpa only [not_le] using not_congr he
  simp only [stableLevyJ1CutJump,he']

end ProSto.Basics
