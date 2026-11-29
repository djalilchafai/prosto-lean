import ProSto.Conditioning.SourceSphereSameGreatCircleNeighborhoods

/-! Positive-probability and actual event-conditioned-expectation setup for
the same-C latitude and rotated longitude-angle families. The surface-coordinate
Jacobian and unequal limiting expectations remain separate obligations. -/

open MeasureTheory Set Topology
open scoped ENNReal

namespace ProSto.Conditioning

def sourceSphere3Repair3OpenLatitude (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 2| < sourceSphere3LatitudeRadius n}

def sourceSphere3Repair3OpenLongitude (n : ℕ) : Set sourceSphere3NullType :=
  {x | |x.1.ofLp 2| < sourceSphere3LatitudeRadius n * |x.1.ofLp 0|}

private theorem sourceSphere3_coordinate_continuous (i : Fin 3) :
    Continuous (fun x : sourceSphere3NullType => x.1.ofLp i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
    continuous_subtype_val)

theorem sourceSphere3Repair3OpenLatitude_isOpen (n : ℕ) :
    IsOpen (sourceSphere3Repair3OpenLatitude n) := by
  change IsOpen ((fun x : sourceSphere3NullType => |x.1.ofLp 2|) ⁻¹'
    Iio (sourceSphere3LatitudeRadius n))
  exact isOpen_Iio.preimage (continuous_abs.comp (sourceSphere3_coordinate_continuous 2))

theorem sourceSphere3Repair3OpenLongitude_isOpen (n : ℕ) :
    IsOpen (sourceSphere3Repair3OpenLongitude n) := by
  apply isOpen_lt
  · exact continuous_abs.comp (sourceSphere3_coordinate_continuous 2)
  · exact continuous_const.mul (continuous_abs.comp (sourceSphere3_coordinate_continuous 0))

private theorem sourceSphere3Repair3_axisPoint : Nonempty sourceSphere3NullType :=
  inferInstance

theorem sourceSphere3Repair3OpenLatitude_nonempty (n : ℕ) :
    (sourceSphere3Repair3OpenLatitude n).Nonempty := by
  let v : SourceSphere3 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩, ?_⟩
  simp [sourceSphere3Repair3OpenLatitude, v, sourceSphere3LatitudeRadius]
  positivity

theorem sourceSphere3Repair3OpenLongitude_nonempty (n : ℕ) :
    (sourceSphere3Repair3OpenLongitude n).Nonempty := by
  let v : SourceSphere3 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩, ?_⟩
  simp [sourceSphere3Repair3OpenLongitude, v, sourceSphere3LatitudeRadius]
  positivity

theorem sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability (n : ℕ) :
    0 < sourceSphere3UniformMeasure (sourceSphere3Repair3LatitudeNeighborhood n) := by
  have hraw : 0 < sourceSphere3HaarMeasure (sourceSphere3Repair3OpenLatitude n) :=
    pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _
      (sourceSphere3Repair3OpenLatitude_isOpen n)
      (sourceSphere3Repair3OpenLatitude_nonempty n)
  have hsubset : sourceSphere3Repair3OpenLatitude n ⊆
      sourceSphere3Repair3LatitudeNeighborhood n := by
    intro x hx
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n
    exact le_of_lt hx
  have hraw' : 0 < sourceSphere3HaarMeasure
      (sourceSphere3Repair3LatitudeNeighborhood n) :=
    lt_of_lt_of_le hraw (measure_mono hsubset)
  rw [sourceSphere3UniformProbability_apply]
  have hmass : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hinv : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  exact ENNReal.mul_pos (ne_of_gt hinv) (ne_of_gt hraw')

theorem sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability (n : ℕ) :
    0 < sourceSphere3UniformMeasure (sourceSphere3Repair3LongitudeNeighborhood n) := by
  have hraw : 0 < sourceSphere3HaarMeasure (sourceSphere3Repair3OpenLongitude n) :=
    pos_iff_ne_zero.mpr <| Measure.IsOpenPosMeasure.open_pos _
      (sourceSphere3Repair3OpenLongitude_isOpen n)
      (sourceSphere3Repair3OpenLongitude_nonempty n)
  have hsubset : sourceSphere3Repair3OpenLongitude n ⊆
      sourceSphere3Repair3LongitudeNeighborhood n := by
    intro x hx
    change |x.1.ofLp 2| ≤ sourceSphere3LatitudeRadius n * |x.1.ofLp 0|
    exact le_of_lt hx
  have hraw' : 0 < sourceSphere3HaarMeasure
      (sourceSphere3Repair3LongitudeNeighborhood n) :=
    lt_of_lt_of_le hraw (measure_mono hsubset)
  rw [sourceSphere3UniformProbability_apply]
  have hmass : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    exact MeasureTheory.Measure.measure_univ_pos.mpr sourceSphere3HaarMeasure_ne_zero
  have hinv : 0 < (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  exact ENNReal.mul_pos (ne_of_gt hinv) (ne_of_gt hraw')

noncomputable def sourceSphere3Repair3LongitudeConditionalExpectation (n : ℕ) : ℝ :=
  sourceSphere3EventConditionalExpectation (sourceSphere3Repair3LongitudeNeighborhood n)

noncomputable def sourceSphere3Repair3LatitudeConditionalExpectation (n : ℕ) : ℝ :=
  sourceSphere3EventConditionalExpectation (sourceSphere3Repair3LatitudeNeighborhood n)

theorem sourceSphere3Repair3LongitudeConditionalExpectation_eq_integral_ratio (n : ℕ) :
    sourceSphere3Repair3LongitudeConditionalExpectation n =
      (∫ x in sourceSphere3Repair3LongitudeNeighborhood n,
        sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) /
      (sourceSphere3UniformMeasure (sourceSphere3Repair3LongitudeNeighborhood n)).toReal :=
  sourceSphere3ConditionalExpectation_eq_normalized_event_integral _
    (sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability n)

theorem sourceSphere3Repair3LatitudeConditionalExpectation_eq_integral_ratio (n : ℕ) :
    sourceSphere3Repair3LatitudeConditionalExpectation n =
      (∫ x in sourceSphere3Repair3LatitudeNeighborhood n,
        sourceSphere3TestFunction x ∂sourceSphere3UniformMeasure) /
      (sourceSphere3UniformMeasure (sourceSphere3Repair3LatitudeNeighborhood n)).toReal :=
  sourceSphere3ConditionalExpectation_eq_normalized_event_integral _
    (sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability n)

end ProSto.Conditioning
