import ProSto.Brownian.BmvarSourcePartitionLaws

/-! Actual uniform subdivisions and their vanishing mesh. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def bmvarUniformPoint (u v : ℝ) (n i : ℕ) : ℝ :=
  u + (v-u) * (min i (n+1) : ℕ) / (n+1)

theorem bmvarUniformPoint_step (u v : ℝ) (n i : ℕ) (hi : i < n+1) :
    bmvarUniformPoint u v n (i+1)-bmvarUniformPoint u v n i = (v-u)/(n+1) := by
  have hi' : i+1 ≤ n+1 := by omega
  simp only [bmvarUniformPoint, min_eq_left hi', min_eq_left hi.le, Nat.cast_add, Nat.cast_one]
  ring

def bmvarUniformPartition (u v : ℝ) (huv : u < v) (n : ℕ) : IntervalPartition u v where
  numSteps := n+1
  numSteps_pos := Nat.succ_pos n
  point := bmvarUniformPoint u v n
  point_zero := by simp [bmvarUniformPoint]
  point_last := by simp [bmvarUniformPoint, ne_of_gt (show (0:ℝ)<n+1 by positivity)]
  point_after_last := by
    intro i hi
    simp [bmvarUniformPoint, min_eq_right hi, ne_of_gt (show (0:ℝ)<n+1 by positivity)]
  point_in_interval := by
    intro i hi
    simp only [bmvarUniformPoint, min_eq_left hi, mem_Icc]
    have hiR : (i : ℝ) ≤ n+1 := by exact_mod_cast hi
    have hn : (0 : ℝ) < n+1 := by positivity
    constructor
    · have h : 0 ≤ (v-u)*(i:ℝ)/(n+1) := by positivity
      linarith
    · have h : (v-u)*(i:ℝ)/(n+1) ≤ v-u := (div_le_iff₀ hn).mpr (by nlinarith)
      linarith
  strict_mono := by
    intro i hi
    have h := bmvarUniformPoint_step u v n i hi
    have hp : 0 < (v-u)/(n+1) := by positivity
    linarith

theorem bmvarUniformPartition_mesh (u v : ℝ) (huv : u < v) (n : ℕ) :
    intervalPartitionMesh (bmvarUniformPartition u v huv n) = (v-u)/(n+1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    exact (bmvarUniformPoint_step u v n i (Finset.mem_range.mp hi)).le
  · have h := Finset.le_sup'
      (fun i => (bmvarUniformPartition u v huv n).point (i+1)-(bmvarUniformPartition u v huv n).point i)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    simpa only [intervalPartitionMesh, bmvarUniformPartition, bmvarUniformPoint_step u v n 0 (Nat.succ_pos n)] using h

theorem bmvarUniformPartition_mesh_tendsto (u v : ℝ) (huv : u < v) :
    Tendsto (fun n => intervalPartitionMesh (bmvarUniformPartition u v huv n)) atTop (𝓝 0) := by
  simp only [bmvarUniformPartition_mesh]
  apply tendsto_const_nhds.div_atTop
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono (fun n => by linarith) h

end ProSto.Brownian
