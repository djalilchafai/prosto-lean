import ProSto.Basics.StableLevyJ1PathSpace
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Actual finite rational left nets of the compact time interval,
including zero and one. These will produce finite-step cadlag path
approximations without an assumed regulation or density contract. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1UniformGridPoint (n : ℕ) (j : Fin (n+2)) : StableLevyJ1Time :=
  ⟨(j.val : ℝ)/((n : ℝ)+1),by
    constructor
    · positivity
    · apply (div_le_one (show 0 < (n : ℝ)+1 by positivity)).mpr
      have hj : j.val ≤ n+1 := Nat.le_of_lt_succ j.isLt
      exact_mod_cast hj⟩

theorem stableLevyJ1UniformGridPoint_zero (n : ℕ) : stableLevyJ1UniformGridPoint n 0 = 0 := by
  apply Subtype.ext
  norm_num [stableLevyJ1UniformGridPoint]

theorem stableLevyJ1UniformGridPoint_one (n : ℕ) : stableLevyJ1UniformGridPoint n (Fin.last (n+1)) = 1 := by
  apply Subtype.ext
  change (((n+1 : ℕ) : ℝ)/((n : ℝ)+1)) = 1
  rw [Nat.cast_add,Nat.cast_one,div_self (by positivity)]

theorem stableLevyJ1UniformGridPoint_left_approx (n : ℕ) (t : StableLevyJ1Time) :
    ∃ j : Fin (n+2),stableLevyJ1UniformGridPoint n j ≤ t ∧
      dist (stableLevyJ1UniformGridPoint n j) t < 1/((n : ℝ)+1) := by
  let M : ℝ := (n : ℝ)+1
  have hM : 0 < M := by dsimp [M];positivity
  let j := Nat.floor (M*(t : ℝ))
  have hfl : (j : ℝ) ≤ M*(t : ℝ) := Nat.floor_le (mul_nonneg hM.le t.property.1)
  have hfu : M*(t : ℝ) < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j ≤ n+1 := by
    have hm : M*(t : ℝ) ≤ (n+1 : ℕ) := by
      push_cast
      exact mul_le_of_le_one_right hM.le t.property.2
    exact_mod_cast hfl.trans hm
  let q : Fin (n+2) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hqt : stableLevyJ1UniformGridPoint n q ≤ t := by
    change (j : ℝ)/M ≤ (t : ℝ)
    exact (div_le_iff₀ hM).mpr (by nlinarith)
  refine ⟨q,hqt,?_⟩
  calc
    dist (stableLevyJ1UniformGridPoint n q) t = (M*(t : ℝ)-(j : ℝ))/M := by
      rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show ((stableLevyJ1UniformGridPoint n q : StableLevyJ1Time) : ℝ) ≤ (t : ℝ) from hqt))]
      change -((j : ℝ)/M-(t : ℝ)) = _
      field_simp
      ring
    _ < 1/M := (div_lt_div_iff_of_pos_right hM).mpr (by linarith)

theorem stableLevyJ1_finite_left_net (η : ℝ) (hη : 0 < η) :
    ∃ G : Finset StableLevyJ1Time,0 ∈ G ∧ 1 ∈ G ∧
      ∀ t : StableLevyJ1Time,∃ q ∈ G,q ≤ t ∧ dist q t < η := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hη
  let G := Finset.univ.image (stableLevyJ1UniformGridPoint n)
  refine ⟨G,?_,?_,fun t => ?_⟩
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,stableLevyJ1UniformGridPoint_zero n⟩
  · exact Finset.mem_image.mpr ⟨Fin.last (n+1),Finset.mem_univ _,stableLevyJ1UniformGridPoint_one n⟩
  · obtain ⟨j,hjt,hjd⟩ := stableLevyJ1UniformGridPoint_left_approx n t
    exact ⟨stableLevyJ1UniformGridPoint n j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hjt,hjd.trans hn⟩

end ProSto.Basics
