import ProSto.Conditioning.SourceSphereSameGreatCirclePositiveBands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Lean-checked angular parametrization and its area Jacobian candidate for
the same-C Borel--Kolmogorov construction. This verifies the differential
Gram factor; identifying the induced surface integral with `toSphere` remains
an explicit residual. -/

open MeasureTheory

namespace ProSto.Conditioning

noncomputable section

abbrev SourceSphere3Coords := Fin 3 → ℝ

def sourceSphere3AngularParam (lat θ : ℝ) : SourceSphere3Coords :=
  ![Real.cos lat * Real.cos θ, Real.sin lat, Real.cos lat * Real.sin θ]

def sourceSphere3AngularLatitudeTangent (lat θ : ℝ) : SourceSphere3Coords :=
  ![-Real.sin lat * Real.cos θ, Real.cos lat, -Real.sin lat * Real.sin θ]

def sourceSphere3AngularLongitudeTangent (lat θ : ℝ) : SourceSphere3Coords :=
  ![-Real.cos lat * Real.sin θ, 0, Real.cos lat * Real.cos θ]

def sourceSphere3AngularPoint (lat θ : ℝ) : sourceSphere3NullType := by
  let v : SourceSphere3 := WithLp.toLp 2 (sourceSphere3AngularParam lat θ)
  have hsum : ∑ i : Fin 3, (sourceSphere3AngularParam lat θ i) ^ 2 = 1 := by
    simp [sourceSphere3AngularParam, Fin.sum_univ_three]
    nlinarith [Real.sin_sq_add_cos_sq lat, Real.sin_sq_add_cos_sq θ]
  have hnorm : ‖v‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rw [hsum]
    norm_num
  exact ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩

theorem sourceSphere3AngularPoint_coordinate (lat θ : ℝ) (i : Fin 3) :
    (sourceSphere3AngularPoint lat θ).1.ofLp i = sourceSphere3AngularParam lat θ i := by
  simp [sourceSphere3AngularPoint]

theorem sourceSphere3AngularPoint_in_fixedGreatCircle_zero (lat : ℝ) :
    sourceSphere3AngularPoint lat 0 ∈ sourceSphere3Repair3GreatCircle := by
  simp [sourceSphere3Repair3GreatCircle, sourceSphere3AngularPoint,
    sourceSphere3AngularParam]

theorem sourceSphere3AngularPoint_in_fixedGreatCircle_pi (lat : ℝ) :
    sourceSphere3AngularPoint lat Real.pi ∈ sourceSphere3Repair3GreatCircle := by
  simp [sourceSphere3Repair3GreatCircle, sourceSphere3AngularPoint,
    sourceSphere3AngularParam]

theorem sourceSphere3AngularPoint_longitudeWedge_iff (lat θ : ℝ) (n : ℕ) :
    sourceSphere3AngularPoint lat θ ∈ sourceSphere3Repair3LongitudeNeighborhood n ↔
      |Real.cos lat * Real.sin θ| ≤
        sourceSphere3LatitudeRadius n * |Real.cos lat * Real.cos θ| := by
  simp [sourceSphere3Repair3LongitudeNeighborhood, sourceSphere3AngularPoint,
    sourceSphere3AngularParam]

def sourceSphere3CoordinateInner (v w : SourceSphere3Coords) : ℝ :=
  v 0 * w 0 + v 1 * w 1 + v 2 * w 2

theorem sourceSphere3AngularParam_unit (lat θ : ℝ) :
    sourceSphere3CoordinateInner (sourceSphere3AngularParam lat θ)
      (sourceSphere3AngularParam lat θ) = 1 := by
  simp [sourceSphere3CoordinateInner, sourceSphere3AngularParam]
  nlinarith [Real.sin_sq_add_cos_sq lat, Real.sin_sq_add_cos_sq θ]

theorem sourceSphere3AngularParam_hasDerivAt_latitude (lat θ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => sourceSphere3AngularParam t θ i)
      (sourceSphere3AngularLatitudeTangent lat θ i) lat := by
  fin_cases i
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLatitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_cos lat).mul_const (Real.cos θ)
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLatitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using Real.hasDerivAt_sin lat
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLatitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_cos lat).mul_const (Real.sin θ)

theorem sourceSphere3AngularParam_hasDerivAt_longitude (lat θ : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => sourceSphere3AngularParam lat t i)
      (sourceSphere3AngularLongitudeTangent lat θ i) θ := by
  fin_cases i
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLongitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_cos θ).const_mul (Real.cos lat)
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLongitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_const θ (Real.sin lat))
  · simpa [sourceSphere3AngularParam, sourceSphere3AngularLongitudeTangent,
      mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sin θ).const_mul (Real.cos lat)

theorem sourceSphere3AngularLatitudeTangent_sq (lat θ : ℝ) :
    sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
      (sourceSphere3AngularLatitudeTangent lat θ) = 1 := by
  simp [sourceSphere3CoordinateInner, sourceSphere3AngularLatitudeTangent]
  nlinarith [Real.sin_sq_add_cos_sq lat, Real.sin_sq_add_cos_sq θ]

theorem sourceSphere3AngularLongitudeTangent_sq (lat θ : ℝ) :
    sourceSphere3CoordinateInner (sourceSphere3AngularLongitudeTangent lat θ)
      (sourceSphere3AngularLongitudeTangent lat θ) = Real.cos lat ^ 2 := by
  simp [sourceSphere3CoordinateInner, sourceSphere3AngularLongitudeTangent]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem sourceSphere3AngularTangents_orthogonal (lat θ : ℝ) :
    sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
      (sourceSphere3AngularLongitudeTangent lat θ) = 0 := by
  simp [sourceSphere3CoordinateInner, sourceSphere3AngularLatitudeTangent,
    sourceSphere3AngularLongitudeTangent]
  ring

theorem sourceSphere3AngularGram_determinant (lat θ : ℝ) :
    sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
        (sourceSphere3AngularLatitudeTangent lat θ) *
        sourceSphere3CoordinateInner (sourceSphere3AngularLongitudeTangent lat θ)
        (sourceSphere3AngularLongitudeTangent lat θ) -
      (sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
        (sourceSphere3AngularLongitudeTangent lat θ)) ^ 2 = Real.cos lat ^ 2 := by
  rw [sourceSphere3AngularLatitudeTangent_sq,
    sourceSphere3AngularLongitudeTangent_sq,
    sourceSphere3AngularTangents_orthogonal]
  ring

theorem sourceSphere3AngularAreaFactor (lat θ : ℝ) :
    Real.sqrt (sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
        (sourceSphere3AngularLatitudeTangent lat θ) *
        sourceSphere3CoordinateInner (sourceSphere3AngularLongitudeTangent lat θ)
        (sourceSphere3AngularLongitudeTangent lat θ) -
      (sourceSphere3CoordinateInner (sourceSphere3AngularLatitudeTangent lat θ)
        (sourceSphere3AngularLongitudeTangent lat θ)) ^ 2) = |Real.cos lat| := by
  rw [sourceSphere3AngularGram_determinant]
  exact Real.sqrt_sq_eq_abs _

end

end ProSto.Conditioning
