import ProSto.Conditioning.SourceSphereLatitudeLongitudeConditionalExpectation

/-! Source-facing candidate neighborhoods for the same fixed great circle
`C = {z = 0}`. The second family is the angular longitude wedge in a rotated
meridian chart: its transverse width is proportional to the remaining radial
coordinate in that chart. The module intentionally stops before claiming a
conditional-expectation limit; the chart-Jacobian comparison is the residual
recorded in the accompanying stage. -/

namespace ProSto.Conditioning

open Set Filter Topology

def sourceSphere3Repair3GreatCircle : Set sourceSphere3NullType :=
  {x | x.1.ofLp 2 = 0}

def sourceSphere3Repair3LatitudeNeighborhood (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n}

def sourceSphere3Repair3LongitudeNeighborhood (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n * |x.1.ofLp 0|}

private theorem sourceSphere3Repair3_coordinate_abs_le_one
    (x : sourceSphere3NullType) (i : Fin 3) : |x.1.ofLp i| ≤ 1 := by
  have hnorm : ‖x.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using x.2
  rw [PiLp.norm_eq_of_L2] at hnorm
  have hnonneg : 0 ≤ ∑ j : Fin 3, (x.1.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum : (∑ j : Fin 3, (x.1.ofLp j) ^ 2) = 1 := by
    have hsq := congrArg (fun y : ℝ => y ^ 2) hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [Real.sq_sqrt hnonneg] at hsq
    norm_num at hsq
    exact hsq
  have hcoord : (x.1.ofLp i) ^ 2 ≤ 1 := by
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => sq_nonneg (x.1.ofLp j)) (Finset.mem_univ i)
    rw [hsum] at hterm
    exact hterm
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x.1.ofLp i)]

theorem sourceSphere3Repair3Latitude_iInter :
    (⋂ n, sourceSphere3Repair3LatitudeNeighborhood n) =
      sourceSphere3Repair3GreatCircle := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h
    change x.1.ofLp 2 = 0
    by_contra hx
    have hp : 0 < |x.1.ofLp 2| := abs_pos.mpr hx
    obtain ⟨n, hn⟩ := (sourceSphere3LatitudeRadius_tendsto_zero.eventually
      (Iio_mem_nhds hp)).exists
    have hband := h n
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n at hband
    exact (not_le_of_gt hn) hband
  · intro hx n
    change x.1.ofLp 2 = 0 at hx
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n
    rw [hx]
    simp only [abs_zero]
    have hr : 0 < sourceSphere3LatitudeRadius n := by
      rw [sourceSphere3LatitudeRadius]
      exact one_div_pos.mpr (by positivity)
    exact le_of_lt hr

theorem sourceSphere3Repair3Longitude_iInter :
    (⋂ n, sourceSphere3Repair3LongitudeNeighborhood n) =
      sourceSphere3Repair3GreatCircle := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h
    change x.1.ofLp 2 = 0
    by_contra hx
    have hp : 0 < |x.1.ofLp 2| := abs_pos.mpr hx
    obtain ⟨n, hn⟩ := (sourceSphere3LatitudeRadius_tendsto_zero.eventually
      (Iio_mem_nhds hp)).exists
    have hr0 : 0 ≤ sourceSphere3LatitudeRadius n := by
      have hr : 0 < sourceSphere3LatitudeRadius n := by
        rw [sourceSphere3LatitudeRadius]
        exact one_div_pos.mpr (by positivity)
      exact le_of_lt hr
    have hx0 := sourceSphere3Repair3_coordinate_abs_le_one x 0
    have hle : sourceSphere3LatitudeRadius n * |x.1.ofLp 0| ≤
        sourceSphere3LatitudeRadius n := by nlinarith
    have hband := h n
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n * |x.1.ofLp 0| at hband
    exact (not_le_of_gt hn) (le_trans hband hle)
  · intro hx n
    change x.1.ofLp 2 = 0 at hx
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n * |x.1.ofLp 0|
    rw [hx]
    simp only [abs_zero]
    have hr : 0 < sourceSphere3LatitudeRadius n := by
      rw [sourceSphere3LatitudeRadius]
      exact one_div_pos.mpr (by positivity)
    exact mul_nonneg (le_of_lt hr) (abs_nonneg _)

end ProSto.Conditioning
