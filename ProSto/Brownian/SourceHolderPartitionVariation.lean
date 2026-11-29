import ProSto.Brownian.BmvarSourceQuadraticLimit

/-! The finite p-variation estimate for Hölder paths beyond the C¹ case. -/
open Filter Set
open scoped Topology
namespace ProSto.Brownian

theorem holder_partition_p_variation {u v : ℝ} {f : ℝ → ℝ} {C α p : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hαp : 1 ≤ α*p)
    (hf : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x < y → |f y-f x| ≤ C * (y-x)^α)
    (δ : IntervalPartition u v) :
    (∑ i ∈ Finset.range δ.numSteps, |f (δ.point (i+1))-f (δ.point i)|^p) ≤
      C^p*(intervalPartitionMesh δ)^(α*p-1)*(v-u) := by
  rw [← δ.step_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hn := Finset.mem_range.mp hi
  let dt := δ.point (i+1)-δ.point i
  have hd : 0 < dt := sub_pos.mpr (δ.strict_mono i hn)
  have h := hf _ (δ.point_in_interval i hn.le) _ (δ.point_in_interval (i+1) hn) (δ.strict_mono i hn)
  calc
    _ ≤ (C * dt^α)^p := Real.rpow_le_rpow (abs_nonneg _) h hp
    _ = C^p * dt^(α*p) := by rw [Real.mul_rpow hC (Real.rpow_nonneg hd.le _),← Real.rpow_mul hd.le]
    _ = C^p * dt^(α*p-1) * dt := by
      rw [show α*p = (α*p-1)+1 by ring] at *
      simp only [add_sub_cancel_right]
      rw [Real.rpow_add hd,Real.rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (δ.step_le_mesh i hn)
        (sub_nonneg.mpr hαp)) (Real.rpow_nonneg hC _)) hd.le

theorem holder_partition_p_variation_tendsto_zero {u v : ℝ} {f : ℝ → ℝ} {C α p : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hαp : 1 < α*p)
    (hf : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x < y → |f y-f x| ≤ C * (y-x)^α) :
    Tendsto (fun δ : IntervalPartition u v =>
      ∑ i ∈ Finset.range δ.numSteps, |f (δ.point (i+1))-f (δ.point i)| ^ p)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  have hm := (tendsto_comap : Tendsto (intervalPartitionMesh (u := u) (v := v)) _ (𝓝 0))
  have he := sub_pos.mpr hαp
  have hl := ((Real.continuous_rpow_const (le_of_lt he)).continuousAt.tendsto.comp hm).const_mul (C^p)
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (holder_partition_p_variation hC hp hαp.le hf)
  simpa only [Real.zero_rpow (ne_of_gt he),mul_zero,zero_mul,Function.comp_apply] using hl.mul_const (v-u)

end ProSto.Brownian
