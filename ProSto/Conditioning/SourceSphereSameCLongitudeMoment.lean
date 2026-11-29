import ProSto.Conditioning.SourceSphereSameCEuclideanAngular
import ProSto.Conditioning.SourceSphereSameCAngularMoments

/-! For the longitude wedges about the original circle z=0, the angular
condition depends only on longitude. Its intersection with the open chart
therefore leaves the second moment of y = sin(latitude) unchanged. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning.SphereSameCLongitude

private abbrev E := SourceSphere3
private abbrev S := sourceSphere3NullType
private abbrev L := Ioo (-(Real.pi / 2)) (Real.pi / 2)
private abbrev T := Ioo (-Real.pi) Real.pi
private abbrev A (n : ℕ) := sourceSphere3Repair3LongitudeNeighborhood n

private def ambientWedge (n : ℕ) : Set E :=
  {x | |x.ofLp 2| ≤ sourceSphere3LatitudeRadius n * |x.ofLp 0|}

private def angles (n : ℕ) : Set ℝ :=
  {θ | |Real.sin θ| ≤ sourceSphere3LatitudeRadius n * |Real.cos θ|}

private theorem ambientWedge_measurable (n : ℕ) : MeasurableSet (ambientWedge n) := by
  apply measurableSet_le <;> fun_prop

private theorem angles_measurable (n : ℕ) : MeasurableSet (angles n) := by
  apply measurableSet_le <;> fun_prop

private theorem wedge_measurable (n : ℕ) : MeasurableSet (A n) :=
  (ambientWedge_measurable n).preimage measurable_subtype_coe

private theorem chart_wedge (n : ℕ) {φ : ℝ} (hφ : φ ∈ L) (θ : ℝ) :
    (sourceSphere3AngularPoint φ θ).1 ∈ ambientWedge n ↔ θ ∈ angles n := by
  change sourceSphere3AngularPoint φ θ ∈ A n ↔ _
  rw [sourceSphere3AngularPoint_longitudeWedge_iff]
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hφ)
  simp only [angles, mem_ofPred_eq, abs_mul, abs_of_pos hc]
  rw [mul_left_comm (sourceSphere3LatitudeRadius n) (Real.cos φ),mul_le_mul_iff_right₀ hc]

/-- The angular width and the latitude moment factor for arbitrary nonnegative
measurable functions of the original y coordinate. -/
private theorem wedge_lintegral (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s in A n, g (s.1.ofLp 1) ∂sourceSphere3HaarMeasure) =
    (∫⁻ φ in L, ENNReal.ofReal (Real.cos φ) * g (Real.sin φ)) *
      (volume.restrict T) (angles n) := by
  let H : E → ℝ≥0∞ := (ambientWedge n).indicator (fun x => g (x.ofLp 1))
  have hH : Measurable H := (hg.comp (by fun_prop)).indicator (ambientWedge_measurable n)
  have hraw := SphereSameCAssembly.actual_toSphere_angular_lintegral H hH
  have hl : (∫⁻ s : S, H s.1 ∂sourceSphere3HaarMeasure) =
      ∫⁻ s in A n, g (s.1.ofLp 1) ∂sourceSphere3HaarMeasure :=
    lintegral_indicator (wedge_measurable n) _
  rw [← hl,hraw]
  let k := ∫⁻ φ in L, ENNReal.ofReal (Real.cos φ) * g (Real.sin φ)
  calc
    _ = ∫⁻ θ in T, (angles n).indicator (fun _ => k) θ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ _
      by_cases hθ : θ ∈ angles n
      · rw [indicator_of_mem hθ]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro φ hφ
        have hp := (chart_wedge n hφ θ).mpr hθ
        simp only [H, indicator_of_mem hp]
        rfl
      · rw [indicator_of_notMem hθ]
        rw [← lintegral_zero]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro φ hφ
        have hp := (chart_wedge n hφ θ).not.mpr hθ
        simp only [H, indicator_of_notMem hp, mul_zero]
    _ = _ := lintegral_indicator_const (angles_measurable n) k

private theorem uniform_eq_smul :
    sourceSphere3UniformMeasure =
      (sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ • sourceSphere3HaarMeasure := by
  ext B hB
  exact sourceSphere3UniformProbability_apply B

/-- The normalized surface law restricted to the literal wedge has y² moment
one third of its mass, at every aperture in the sequence. -/
theorem wedge_y_sq_integral (n : ℕ) :
    (∫ x in sourceSphere3Repair3LongitudeNeighborhood n, (x.1.ofLp 1)^2 ∂sourceSphere3UniformMeasure) =
      (sourceSphere3UniformMeasure (sourceSphere3Repair3LongitudeNeighborhood n)).toReal / 3 := by
  have hmass := wedge_lintegral n (fun _ => 1) measurable_const
  simp only [setLIntegral_const, one_mul, mul_one, SphereSameCAngularMoments.lintegral_cos] at hmass
  have hm := wedge_lintegral n (fun y => ENNReal.ofReal (y^2)) (by fun_prop)
  rw [SphereSameCAngularMoments.lintegral_cos_mul_sin_sq] at hm
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => sq_nonneg _))
    (by fun_prop), uniform_eq_smul, Measure.restrict_smul, lintegral_smul_measure]
  change (((sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ *
    (∫⁻ x in A n, ENNReal.ofReal (x.1.ofLp 1 ^ 2) ∂sourceSphere3HaarMeasure))).toReal =
      (((sourceSphere3HaarFinite.mass : ℝ≥0∞)⁻¹ * sourceSphere3HaarMeasure (A n))).toReal / 3
  rw [hm, hmass]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num
  ring

/-- Under the uniform probability conditioned on the actual wedge, the
original y coordinate has second moment exactly one third. -/
theorem wedge_conditional_y_sq (n : ℕ) :
    0 < (sourceSphere3UniformMeasure (sourceSphere3Repair3LongitudeNeighborhood n)).toReal ∧
    (∫ x in sourceSphere3Repair3LongitudeNeighborhood n, (x.1.ofLp 1)^2 ∂sourceSphere3UniformMeasure) /
      (sourceSphere3UniformMeasure (sourceSphere3Repair3LongitudeNeighborhood n)).toReal = 1/3 := by
  have hp := ENNReal.toReal_pos (sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability n).ne'
    (measure_lt_top _ _).ne
  refine ⟨hp, ?_⟩
  rw [wedge_y_sq_integral n]
  field_simp

end ProSto.Conditioning.SphereSameCLongitude
