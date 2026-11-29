import ProSto.Brownian.ItoSourceQuadraticSampling
import ProSto.Brownian.BmvarUniformPartitions

/-! The actual dyadic elementary Brownian sums are the source left-endpoint
 quadratic sums, with their original-space L2 limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

def itoSourceQuadraticPartition (T : ℝ≥0) (hT : 0 < T) (n : ℕ) : IntervalPartition 0 (T : ℝ) :=
  bmvarUniformPartition 0 (T : ℝ) (show (0 : ℝ) < T from hT) (2^n-1)

lemma itoSourceQuadraticPartition_steps (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    (itoSourceQuadraticPartition T hT n).numSteps=2^n := by
  change 2^n-1+1=2^n
  have hp : 0 < (2 : ℕ)^n := by positivity
  omega

lemma itoSourceQuadraticPartition_point (T : ℝ≥0) (hT : 0 < T) (n i : ℕ)
    (hi : i ≤ 2^n) :
    ((itoSourceQuadraticPartition T hT n).point i).toNNReal=itoSourceDyadicGrid T n i := by
  have he : 2^n-1+1=2^n := by
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega
  have heR : ((2^n-1 : ℕ) : ℝ)+1=(2 : ℝ)^n := by exact_mod_cast he
  apply NNReal.eq
  change ((bmvarUniformPoint 0 (T : ℝ) (2^n-1) i).toNNReal : ℝ) = _
  have hp : bmvarUniformPoint 0 (T : ℝ) (2^n-1) i = (T : ℝ)*(i : ℝ)/(2 : ℝ)^n := by
    unfold bmvarUniformPoint
    rw [he,min_eq_left hi]
    rw [heR]
    ring
  rw [hp,Real.coe_toNNReal _ (by positivity)]
  simp [itoSourceDyadicGrid]

lemma itoSourceQuadraticPartition_mesh (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    intervalPartitionMesh (itoSourceQuadraticPartition T hT n)=(T : ℝ)*(1/2 : ℝ)^n := by
  unfold itoSourceQuadraticPartition
  rw [bmvarUniformPartition_mesh]
  have he : 2^n-1+1=2^n := by
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega
  have heR : ((2^n-1 : ℕ) : ℝ)+1=(2 : ℝ)^n := by exact_mod_cast he
  simp [sub_zero,div_eq_mul_inv,inv_pow]

lemma itoSourceQuadraticPartition_mesh_tendsto (T : ℝ≥0) (hT : 0 < T) :
    Tendsto (fun n => intervalPartitionMesh (itoSourceQuadraticPartition T hT n)) atTop (𝓝 0) := by
  simp only [itoSourceQuadraticPartition_mesh]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).const_mul (T : ℝ)

lemma itoSourceQuadratic_sum_partition (hB : IsSourceFilteredBrownian 1 P F B)
    (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    (itoSourceQuadraticDyadic hB T n).sum (B := B) 0 =
      brownianQuadraticPartitionLeft (fun t ω => B t ω 0) (itoSourceQuadraticPartition T hT n) := by
  funext ω
  unfold ItoSourceDyadicElement.sum itoSourceElementarySum brownianQuadraticPartitionLeft
    quadraticStochasticLeftSum
  rw [itoSourceQuadraticPartition_steps]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 2^n := Finset.mem_range.mp hi
  dsimp only
  rw [itoSourceQuadraticPartition_point T hT n i hi'.le,
    itoSourceQuadraticPartition_point T hT n (i+1) (by omega)]
  rfl

lemma itoSourceQuadratic_sum_L2 (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun ω =>
      (itoSourceQuadraticDyadic hB T n).sum (B := B) 0 ω-sourceQuadraticIto B T ω) 2 P)
      atTop (𝓝 0) := by
  by_cases hT : T = 0
  · subst T
    have he (n : ℕ) : eLpNorm (fun ω =>
        (itoSourceQuadraticDyadic hB 0 n).sum (B := B) 0 ω-sourceQuadraticIto B 0 ω) 2 P=0 := by
      rw [eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
      filter_upwards [hB.zero_ae] with ω hω
      simp [ItoSourceDyadicElement.sum,itoSourceElementarySum,itoSourceQuadraticDyadic,
        itoSourceDyadicGrid,sourceQuadraticIto,hω]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · have hTp : 0 < T := pos_iff_ne_zero.mpr hT
    have hmesh : Tendsto (itoSourceQuadraticPartition T hTp) atTop
        (comap intervalPartitionMesh (𝓝 0)) :=
      tendsto_comap_iff.mpr (itoSourceQuadraticPartition_mesh_tendsto T hTp)
    have ht := (sourceQuadratic_all_mesh_limits hB T).1.comp hmesh
    simpa only [Function.comp_def,itoSourceQuadratic_sum_partition hB T hTp] using ht

end
end ProSto.Brownian
