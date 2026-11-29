import ProSto.Conditioning.SourceSphereSameGreatCirclePositiveBands

/-! The two tangential coordinate squares have the same conditional mean on the
closed latitude band by rotation invariance. Their sum is one minus the normal
coordinate square, which is at most the squared band radius. -/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace ProSto.Conditioning.SphereSameCLatitude

abbrev S := sourceSphere3NullType
abbrev E := SourceSphere3
abbrev P := sourceSphere3UniformMeasure

private def sphereRotation (u : E ≃ₗᵢ[ℝ] E) : S ≃ₜ S where
  toFun x := ⟨u x.1, by simp⟩
  invFun x := ⟨u.symm x.1, by simp⟩
  left_inv x := Subtype.ext (u.symm_apply_apply x.1)
  right_inv x := Subtype.ext (u.apply_symm_apply x.1)
  continuous_toFun := (u.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (u.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem rotation_cone (u : E ≃ₗᵢ[ℝ] E) (A : Set S) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereRotation u ⁻¹' A)) =
      u ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨r,hr,u p.1,⟨sphereRotation u p,hp,rfl⟩,(u.map_smul _ _).symm⟩
  · rintro ⟨r,hr,y,⟨p,hp,rfl⟩,hy⟩
    refine ⟨r,hr,u.symm p.1,⟨(sphereRotation u).symm p,?_,rfl⟩,?_⟩
    · simpa using hp
    · apply u.injective
      simpa using hy

private theorem rotation_uniform (u : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereRotation u) P P := by
  have hu := (sphereRotation u).continuous.measurable
  refine ⟨hu, ?_⟩
  have hgen : (inferInstance : MeasurableSpace S) =
      MeasurableSpace.generateFrom {s | IsOpen s} := by
    rw [BorelSpace.measurable_eq (α := S), borel]
  have hopen (s : Set S) (hs : IsOpen s) :
      P.map (sphereRotation u) s = P s := by
    rw [Measure.map_apply hu hs.measurableSet, sourceSphere3UniformProbability_apply,
      sourceSphere3UniformProbability_apply,
      Measure.toSphere_apply' (μ := (volume : Measure E)) (hs.preimage (sphereRotation u).continuous).measurableSet,
      Measure.toSphere_apply' (μ := (volume : Measure E)) hs.measurableSet,rotation_cone]
    rw [u.measurePreserving.measure_preimage
      (isOpen_Ioo.smul_sphere one_ne_zero (by simp) hs).measurableSet.nullMeasurableSet]
  exact MeasureTheory.ext_of_generate_finite {s | IsOpen s} hgen isPiSystem_isOpen
    (fun s hs => hopen s hs) (hopen univ isOpen_univ)

abbrev coordSq (i : Fin 3) (x : S) : ℝ := (x.1.ofLp i) ^ 2

theorem coordSq_sum (x : S) : coordSq 0 x + coordSq 1 x + coordSq 2 x = 1 := by
  have hn : ‖x.1‖ = 1 := by simp
  rw [PiLp.norm_eq_of_L2] at hn
  have h := congrArg (fun t : ℝ => t ^ 2) hn
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three,one_pow] at h
  rw [Real.sq_sqrt (by positivity)] at h
  exact h

theorem coordSq_integrable (i : Fin 3) : Integrable (coordSq i) P := by
  apply Integrable.of_bound (by unfold coordSq; fun_prop) 1
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x.1.ofLp j)) (Finset.mem_univ i)
  exact h.trans_eq (by simpa only [Fin.sum_univ_three] using coordSq_sum x)

theorem integral_sq_sum (A : Set S) :
    (∫ x in A, coordSq 0 x ∂P) + (∫ x in A, coordSq 1 x ∂P) + (∫ x in A, coordSq 2 x ∂P)
      = (P A).toReal := by
  have hi (i : Fin 3) : Integrable (coordSq i) (P.restrict A) := (coordSq_integrable i).restrict
  rw [← integral_add (hi 0) (hi 1)]
  change (∫ x in A, (coordSq 0 + coordSq 1) x ∂P) + _ = _
  rw [← integral_add ((hi 0).add (hi 1)) (hi 2)]
  simp_rw [Pi.add_apply, coordSq_sum]
  simp [Measure.real]

theorem normal_moment_bounds (A : Set S) (hA : MeasurableSet A) (r : ℝ)
    (h : ∀ x ∈ A, |x.1.ofLp 2| ≤ r) :
    0 ≤ (∫ x in A, coordSq 2 x ∂P) ∧
      (∫ x in A, coordSq 2 x ∂P) ≤ (P A).toReal * r ^ 2 := by
  refine ⟨setIntegral_nonneg hA (fun _ _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∫ x in A, r ^ 2 ∂P := by
      apply setIntegral_mono_on (coordSq_integrable 2).integrableOn (integrable_const _) hA
      intro x hx
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    _ = _ := by simp [Measure.real]

private abbrev swap01 : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)

private theorem latitude_measurable (n : ℕ) : MeasurableSet (sourceSphere3Repair3LatitudeNeighborhood n) := by
  change MeasurableSet ((fun x : S => |x.1.ofLp 2|) ⁻¹' Iic _)
  exact measurableSet_Iic.preimage (by fun_prop)

private theorem latitude_swap (n : ℕ) :
    (∫ x in sourceSphere3Repair3LatitudeNeighborhood n, coordSq 1 x ∂P) =
    (∫ x in sourceSphere3Repair3LatitudeNeighborhood n, coordSq 0 x ∂P) := by
  let u := sphereRotation swap01
  have h0 (x : S) : coordSq 0 (u x) = coordSq 1 x := by rfl
  have hinv : u ⁻¹' sourceSphere3Repair3LatitudeNeighborhood n =
      sourceSphere3Repair3LatitudeNeighborhood n := by rfl
  have hr := (rotation_uniform swap01).restrict_preimage (latitude_measurable n)
  change MeasurePreserving u (P.restrict (u ⁻¹' _)) _ at hr
  rw [hinv] at hr
  simpa only [h0] using hr.integral_comp u.measurableEmbedding (coordSq 0)

theorem conditional_gap_bounds (n : ℕ) :
    0 ≤ 1/2 - sourceSphere3Repair3LatitudeConditionalExpectation n ∧
    1/2 - sourceSphere3Repair3LatitudeConditionalExpectation n ≤ sourceSphere3LatitudeRadius n ^ 2 / 2 := by
  let A := sourceSphere3Repair3LatitudeNeighborhood n
  have hm : 0 < (P A).toReal := ENNReal.toReal_pos
    (sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability n).ne' (measure_lt_top _ _).ne
  have hsum := integral_sq_sum A
  rw [show (∫ x in A,coordSq 1 x ∂P) = ∫ x in A,coordSq 0 x ∂P from latitude_swap n] at hsum
  have hv := normal_moment_bounds A (latitude_measurable n) (sourceSphere3LatitudeRadius n) (fun _ hx => hx)
  change 0 ≤ 1 / 2 - (∫ x in A, coordSq 0 x ∂P) / (P A).toReal ∧ _
  have hid : 1 / 2 - (∫ x in A, coordSq 0 x ∂P) / (P A).toReal =
      (∫ x in A, coordSq 2 x ∂P) / (2 * (P A).toReal) := by
    field_simp [hm.ne']
    linarith
  change 0 ≤ 1 / 2 - (∫ x in A, coordSq 0 x ∂P) / (P A).toReal ∧
      1 / 2 - (∫ x in A, coordSq 0 x ∂P) / (P A).toReal ≤ _
  rw [hid]
  refine ⟨div_nonneg hv.1 (by positivity), ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith [hv.2]

theorem latitude_conditionalExpectation_tendsto_half :
    Tendsto sourceSphere3Repair3LatitudeConditionalExpectation atTop (𝓝 (1/2 : ℝ)) := by
  have hb : Tendsto (fun n => sourceSphere3LatitudeRadius n ^ 2 / 2) atTop (𝓝 (0:ℝ)) := by
    simpa using (sourceSphere3LatitudeRadius_tendsto_zero.pow 2).div_const 2
  have hg := squeeze_zero (fun n => (conditional_gap_bounds n).1)
    (fun n => (conditional_gap_bounds n).2) hb
  have hc : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
  simpa only [sub_sub_cancel, sub_zero] using hc.sub hg

end ProSto.Conditioning.SphereSameCLatitude
