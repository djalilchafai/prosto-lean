import ProSto.Martingales.ContinuousLocalPhysicalDyadicLeftProcesses
import ProSto.Martingales.ContinuousLocalGridEnergy

/-! Physical dyadic grids clamped at arbitrary finite horizons. Their
mesh bounds and exact agreement with the already constructed finite left
processes are deterministic identities, including zero horizon. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_clampedPhysicalGrid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min T (continuousLocal_physicalDyadicTime n i)

lemma continuousLocal_clampedPhysicalGrid_mono (T : ℝ≥0) (n : ℕ) :
    Monotone (continuousLocal_clampedPhysicalGrid T n) :=
  fun i j hij => min_le_min le_rfl (continuousLocal_physicalDyadicTime_mono n hij)

lemma continuousLocal_clampedPhysicalGrid_zero (T : ℝ≥0) (n : ℕ) :
    continuousLocal_clampedPhysicalGrid T n 0=0 := by
  simp [continuousLocal_clampedPhysicalGrid,continuousLocal_physicalDyadicTime_zero]

lemma continuousLocal_clampedPhysicalGrid_last (T : ℝ≥0) (J n : ℕ) (hT : T ≤ (J : ℝ≥0)) :
    continuousLocal_clampedPhysicalGrid T n (J*(2 : ℕ)^n)=T := by
  simp only [continuousLocal_clampedPhysicalGrid,continuousLocal_physicalDyadicTime_integer_horizon,min_eq_left hT]

private lemma continuousLocal_min_gap (c x y : ℝ) (hxy : x ≤ y) :
    min c y-min c x ≤ y-x := by
  by_cases hcx : c ≤ x
  · rw [min_eq_left (hcx.trans hxy),min_eq_left hcx]
    linarith
  · have hxc : x ≤ c := le_of_not_ge hcx
    rw [min_eq_right hxc]
    exact sub_le_sub_right (min_le_right c y) x

lemma continuousLocal_physicalDyadic_step (n i : ℕ) :
    (continuousLocal_physicalDyadicTime n (i+1) : ℝ)-
      (continuousLocal_physicalDyadicTime n i : ℝ)=1/(2 : ℝ)^n := by
  unfold continuousLocal_physicalDyadicTime
  push_cast
  ring

lemma continuousLocal_clampedPhysicalGrid_step (T : ℝ≥0) (n i : ℕ) :
    (continuousLocal_clampedPhysicalGrid T n (i+1) : ℝ)-
      (continuousLocal_clampedPhysicalGrid T n i : ℝ) ≤ 1/(2 : ℝ)^n := by
  change ((min T (continuousLocal_physicalDyadicTime n (i+1)) : ℝ≥0) : ℝ)-
    ((min T (continuousLocal_physicalDyadicTime n i) : ℝ≥0) : ℝ) ≤ _
  simp only [NNReal.coe_min]
  exact (continuousLocal_min_gap _ _ _
    (show (continuousLocal_physicalDyadicTime n i : ℝ) ≤
      (continuousLocal_physicalDyadicTime n (i+1) : ℝ) from
        continuousLocal_physicalDyadicTime_mono n (Nat.le_succ i))).trans_eq
          (continuousLocal_physicalDyadic_step n i)

lemma continuousLocal_clampedPhysicalGrid_left_transform {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (J n : ℕ) (ω : Ω) :
    continuousLocal_gridTransform M (continuousLocal_clampedPhysicalGrid T n)
      (fun i => M (continuousLocal_clampedPhysicalGrid T n i)) (J*(2 : ℕ)^n) ω=
      continuousLocal_physicalLeftProcess M J n T ω := by
  unfold continuousLocal_gridTransform continuousLocal_gridTerm continuousLocal_clampedPhysicalGrid
    continuousLocal_physicalLeftProcess continuousLocal_simpleLeftSum
  apply Finset.sum_congr rfl
  intro i hi
  exact (continuousLocal_leftWeight_clamp M (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) i T ω).symm

end
end ProSto.Martingales
