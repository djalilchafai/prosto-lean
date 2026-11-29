import ProSto.Conditioning.SourceSphereSameCAngularConeAssembly

/-! Continuation from the frozen product-space spherical substitution.
This module connects the product coordinates to actual Euclidean volume.
No conditional-expectation limit is asserted. -/
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning.SphereSameCAssembly

def regroup (x : E) : (ℝ×ℝ)×ℝ :=
  Prod.swap (Prod.map id (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ×ℝ)
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1) x.ofLp))

lemma regroup_apply (x : E) : regroup x=((x.ofLp 0,x.ofLp 2),x.ofLp 1) := rfl

lemma regroup_measurePreserving : MeasurePreserving regroup volume volume := by
  have h0 := PiLp.volume_preserving_ofLp (Fin 3)
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (1 : Fin 3)
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h3 : MeasurePreserving (Prod.swap : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×ℝ) :=
    Measure.measurePreserving_swap
  exact h3.comp (h2.comp (h1.comp h0))

def ungroup (p : (ℝ×ℝ)×ℝ) : E := WithLp.toLp 2 ![p.1.1,p.2,p.1.2]

lemma ungroup_measurable : Measurable ungroup := by
  unfold ungroup
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> fun_prop

lemma ungroup_regroup (x : E) : ungroup (regroup x)=x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

/-- Actual Euclidean volume is exactly the product-coordinate volume; this
is a measure statement, not an identification of Euclidean and max norms. -/
lemma euclidean_lintegral_regroup (F : E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : E,F x) = ∫⁻ p : (ℝ×ℝ)×ℝ,F (ungroup p) := by
  have h := regroup_measurePreserving.lintegral_comp (hF.comp ungroup_measurable)
  simpa only [Function.comp_def,ungroup_regroup] using h

lemma ungroup_sphericalProduct (r φ θ : ℝ) :
    ungroup (sphericalProduct r φ θ)=r • (sourceSphere3AngularPoint φ θ).1 := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [ungroup,sphericalProduct,sourceSphere3AngularPoint,sourceSphere3AngularParam,mul_assoc]

/-- Spherical substitution for the actual Euclidean volume, with all angular
coverage supplied by the previously proved two-polar product formula. -/
theorem euclidean_spherical_lintegral (F : E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : E,F x) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (p.1^2*Real.cos p.2)*F (p.1 • (sourceSphere3AngularPoint p.2 θ).1) := by
  rw [euclidean_lintegral_regroup F hF,sphericalProduct_lintegral (fun p => F (ungroup p)) (hF.comp ungroup_measurable)]
  simp_rw [ungroup_sphericalProduct]


lemma angularPoint_val_measurable :
    Measurable (fun p : ℝ×ℝ => (sourceSphere3AngularPoint p.1 p.2).1) := by
  change Measurable (fun p : ℝ×ℝ => WithLp.toLp 2 (sourceSphere3AngularParam p.1 p.2))
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> dsimp [sourceSphere3AngularParam] <;> fun_prop

lemma angularPoint_norm (φ θ : ℝ) : ‖(sourceSphere3AngularPoint φ θ).1‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using (sourceSphere3AngularPoint φ θ).2

lemma angularPoint_smul_norm (r φ θ : ℝ) (hr : 0<r) :
    ‖r • (sourceSphere3AngularPoint φ θ).1‖=r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,angularPoint_norm,mul_one]

lemma angularPoint_smul_direction (r φ θ : ℝ) (hr : 0<r) :
    ProSto.Gaussian.sphereGaussianDirection (r • (sourceSphere3AngularPoint φ θ).1)=
      (sourceSphere3AngularPoint φ θ).1 := by
  unfold ProSto.Gaussian.sphereGaussianDirection
  rw [angularPoint_smul_norm r φ θ hr,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

lemma radialWeight_integral :
    (∫⁻ r : ℝ in Ioi 0,ENNReal.ofReal (r^2)*radialGate r)=(3:ℝ≥0∞)⁻¹ := by
  have hf : (fun r : ℝ => ENNReal.ofReal (r^2)*radialGate r)=
      (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal (r^2)) := by
    funext r
    by_cases hr : r<1 <;> simp [radialGate,Set.indicator,hr]
  have hs : Iio (1:ℝ)∩Ioi 0=Ioo 0 1 := by ext r; simp [and_comm]
  rw [hf,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hs]
  have hm : Measure.volumeIoiPow 2 (Iio (⟨1,by norm_num⟩ : Ioi (0:ℝ))) =
      ∫⁻ r : ℝ in Ioo 0 1,ENNReal.ofReal (r^2) := by
    rw [Measure.volumeIoiPow,withDensity_apply _ measurableSet_Iio,
      setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r^2)),
      image_subtype_val_Ioi_Iio]
  rw [← hm,Measure.volumeIoiPow_apply_Iio]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Thin ambient version of the existing subtype-valued chart. Keeping the
unit-norm proof out of its data avoids expensive dependent elaboration. -/
def angularVector (φ θ : ℝ) : E := WithLp.toLp 2 (sourceSphere3AngularParam φ θ)

lemma angularVector_eq_pointVal (φ θ : ℝ) :
    angularVector φ θ=(sourceSphere3AngularPoint φ θ).1 := rfl

lemma angularVector_measurable : Measurable (fun p : ℝ×ℝ => angularVector p.1 p.2) := by
  unfold angularVector
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> dsimp [sourceSphere3AngularParam] <;> fun_prop

lemma angularVector_norm (φ θ : ℝ) : ‖angularVector φ θ‖=1 := by
  rw [angularVector_eq_pointVal]
  exact angularPoint_norm φ θ

lemma angularVector_smul_norm (r φ θ : ℝ) (hr : 0<r) : ‖r • angularVector φ θ‖=r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,angularVector_norm,mul_one]

lemma angularVector_smul_direction (r φ θ : ℝ) (hr : 0<r) :
    ProSto.Gaussian.sphereGaussianDirection (r • angularVector φ θ)=angularVector φ θ := by
  unfold ProSto.Gaussian.sphereGaussianDirection
  rw [angularVector_smul_norm r φ θ hr,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

lemma euclidean_sphericalVector_lintegral (F : E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : E,F x) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (p.1^2*Real.cos p.2)*F (p.1 • angularVector p.2 θ) := by
  simpa only [angularVector_eq_pointVal] using euclidean_spherical_lintegral F hF

lemma angularVector_swap_measurable : Measurable (fun p : ℝ×ℝ => angularVector p.2 p.1) := by
  unfold angularVector
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> dsimp [sourceSphere3AngularParam] <;> fun_prop

lemma weightedAngular_measurable (H : E → ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (Real.cos p.2)*H (angularVector p.2 p.1)) := by
  have hcos : Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (Real.cos p.2)) := by fun_prop
  have hcomp : Measurable (fun p : ℝ×ℝ => H (angularVector p.2 p.1)) :=
    hH.comp angularVector_swap_measurable
  exact hcos.mul hcomp

lemma coneAngular_point (H : E → ℝ≥0∞) (r φ θ : ℝ) (hr : 0<r) :
    (ball (0:E) 1).indicator (fun x => H (ProSto.Gaussian.sphereGaussianDirection x))
      (r • angularVector φ θ)=H (angularVector φ θ)*radialGate r := by
  by_cases ht : r<1
  · have hm : r • angularVector φ θ∈ball (0:E) 1 := by
      rwa [Metric.mem_ball,dist_zero_right,angularVector_smul_norm r φ θ hr]
    rw [Set.indicator_of_mem hm,angularVector_smul_direction r φ θ hr]
    simp only [radialGate,ite_eq_left ht,mul_one]
  · have hm : r • angularVector φ θ∉ball (0:E) 1 := by
      rwa [Metric.mem_ball,dist_zero_right,angularVector_smul_norm r φ θ hr]
    rw [Set.indicator_of_notMem hm]
    simp only [radialGate,ite_eq_right ht,mul_zero]

lemma radial_angular_separation (Q : ℝ → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
      (ENNReal.ofReal (p.1^2)*radialGate p.1)*Q p.2) =
      (3:ℝ≥0∞)⁻¹*(∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),Q φ) := by
  let W : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^2)*radialGate r
  have hW : Measurable W := (by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal (r^2))).mul
    radialGate_measurable
  change (∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),W p.1*Q p.2 ∂ (volume : Measure ℝ).prod (volume : Measure ℝ))=_
  rw [setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p : ℝ×ℝ => W p.1*Q p.2)
    ((hW.comp measurable_fst).mul (hQ.comp measurable_snd)).aemeasurable]
  simp_rw [lintegral_const_mul _ hQ]
  rw [lintegral_mul_const _ hW,radialWeight_integral]

lemma measurable_section (Q : ℝ → ℝ → ℝ≥0∞)
    (h : Measurable (fun p : ℝ×ℝ => Q p.1 p.2)) (θ : ℝ) : Measurable (Q θ) :=
  h.of_uncurry_left

set_option maxHeartbeats 500000 in
lemma euclidean_ball_angular_lintegral (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x : E in ball 0 1,H (ProSto.Gaussian.sphereGaussianDirection x)) =
      (3:ℝ≥0∞)⁻¹*(∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (Real.cos φ)*H (angularVector φ θ)) := by
  let F : E → ℝ≥0∞ := (ball (0:E) 1).indicator
    (fun x => H (ProSto.Gaussian.sphereGaussianDirection x))
  have hF : Measurable F :=
    (hH.comp ProSto.Gaussian.sphereGaussianDirection_measurable).indicator measurableSet_ball
  let Q : ℝ → ℝ → ℝ≥0∞ := fun θ φ =>
    ENNReal.ofReal (Real.cos φ)*H (angularVector φ θ)
  have hQjoint : Measurable (fun q : ℝ×ℝ => Q q.1 q.2) := weightedAngular_measurable H hH
  have hQ (θ : ℝ) : Measurable (Q θ) := measurable_section Q hQjoint θ
  have hθ : Measurable (fun θ => ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),Q θ φ) :=
    Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict
      (Ioo (-(Real.pi/2)) (Real.pi/2))) hQjoint
  have hleft : (∫⁻ x : E,F x) =
      ∫⁻ x : E in ball 0 1,H (ProSto.Gaussian.sphereGaussianDirection x) :=
    lintegral_indicator measurableSet_ball _
  have hraw := euclidean_sphericalVector_lintegral F hF
  rw [hleft] at hraw
  rw [hraw]
  calc
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
          (ENNReal.ofReal (p.1^2)*radialGate p.1)*Q θ p.2 := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθmem
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [show F (p.1 • angularVector p.2 θ)=H (angularVector p.2 θ)*radialGate p.1 from
        coneAngular_point H p.1 p.2 θ hp.1,ENNReal.ofReal_mul (sq_nonneg p.1)]
      dsimp only [Q]
      ac_rfl
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (3:ℝ≥0∞)⁻¹*(∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),Q θ φ) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθmem
      exact radial_angular_separation (Q θ) (hQ θ)
    _ = _ := lintegral_const_mul _ hθ

/-- Actual raw toSphere angular integral in the thin ambient chart. -/
theorem actual_toSphere_angularVector_lintegral
    (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s : sphere (0:E) 1,H s ∂(volume : Measure E).toSphere) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (Real.cos φ)*H (angularVector φ θ) := by
  rw [actual_toSphere_lintegral_eq_three_mul_ball H hH,euclidean_ball_angular_lintegral H hH]
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

/-- Existing subtype-valued chart version of the actual raw toSphere identity. -/
theorem actual_toSphere_angular_lintegral
    (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s : sphere (0:E) 1,H s ∂(volume : Measure E).toSphere) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (Real.cos φ)*H (sourceSphere3AngularPoint φ θ).1 := by
  simpa only [angularVector_eq_pointVal] using actual_toSphere_angularVector_lintegral H hH

end ProSto.Conditioning.SphereSameCAssembly
