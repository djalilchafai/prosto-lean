import ProSto.Gaussian.SourceKalmanStateObservation
import ProSto.Gaussian.ConditionalRegressionKernel

/-! Original-space observation and posterior kernels at time zero of the
scalar Kalman exercise, including all singular scalar cases. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

/-- Conditioning one independent centered Gaussian summand on their sum.
The residual is independent of the sum even if either variance vanishes. -/
theorem kalman_centered_sum_conditional_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X E : Ω → ℝ) (hx : Measurable X) (he : Measurable E) (hind : IndepFun X E P)
    (v u : ℝ≥0) (hX : HasLaw X (gaussianReal 0 v) P) (hE : HasLaw E (gaussianReal 0 u) P) :
    condDistrib X (X+E) P =ᵐ[P.map (X+E)] fun y =>
      gaussianReal ((v:ℝ)/((v:ℝ)+u)*y) (((v:ℝ)*u/((v:ℝ)+u)).toNNReal) := by
  let k := (v:ℝ)/((v:ℝ)+u)
  let S := X+E
  let R := X - k • S
  have hS : Measurable S := hx.add he
  have hR : Measurable R := hx.sub (measurable_const.smul hS)
  have hX2 : MemLp X 2 P := hX.memLp (memLp_id_gaussianReal 2)
  have hE2 : MemLp E 2 P := hE.memLp (memLp_id_gaussianReal 2)
  have hS2 : MemLp S 2 P := hX2.add hE2
  have hR2 : MemLp R 2 P := hX2.sub (hS2.const_smul k)
  have hXV : Var[X;P]=(v:ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  have hEV : Var[E;P]=(u:ℝ) := hE.variance_eq.trans variance_id_gaussianReal
  have hCov : cov[X,E;P]=0 := hind.covariance_eq_zero hX2 hE2
  have hXS : cov[X,S;P]=(v:ℝ) := by
    change cov[X,X+E;P]=_
    rw [covariance_add_right hX2 hX2 hE2,covariance_self hx.aemeasurable,hXV,hCov,add_zero]
  have hSX : cov[S,X;P]=(v:ℝ) := (covariance_comm _ _).trans hXS
  have hSS : cov[S,S;P]=(v:ℝ)+u := by
    rw [covariance_self hS.aemeasurable]
    change Var[X+E;P]=_
    rw [hind.variance_add hX2 hE2,hXV,hEV]
  have hk : k*((v:ℝ)+u)=v := by
    dsimp only [k]
    by_cases h : (v:ℝ)+u=0
    · have hv : (v:ℝ)=0 := by linarith [v.coe_nonneg,u.coe_nonneg]
      simp [h,hv]
    · field_simp
  have hSR : cov[S,R;P]=0 := by
    change cov[S,X-k • S;P]=_
    rw [covariance_sub_right hS2 hX2 (hS2.const_smul k),covariance_smul_right,hSX,hSS,hk,sub_self]
  have hVR : Var[R;P]=(v:ℝ)*u/((v:ℝ)+u) := by
    rw [← covariance_self hR.aemeasurable]
    calc
      cov[R,R;P] = cov[X,R;P] - k*cov[S,R;P] := by
        rw [show cov[R,R;P]=cov[X-k • S,R;P] from rfl,
          covariance_sub_left hX2 (hS2.const_smul k) hR2,covariance_smul_left]
      _ = (v:ℝ)-k*v := by
        rw [show cov[X,R;P]=cov[X,X-k • S;P] from rfl,
          covariance_sub_right hX2 hX2 (hS2.const_smul k),covariance_smul_right,
          covariance_self hx.aemeasurable,hXV,hXS,hSR,mul_zero,sub_zero]
      _ = _ := by
        dsimp only [k]
        by_cases h : (v:ℝ)+u=0
        · have hv : (v:ℝ)=0 := by linarith [v.coe_nonneg,u.coe_nonneg]
          simp [h,hv]
        · field_simp
          ring
  let A : (ℝ×ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := (ContinuousLinearMap.fst ℝ ℝ ℝ)-k • A
  have hG : HasGaussianLaw (fun ω => (S ω,R ω)) P :=
    (hind.hasGaussianLaw hX.hasGaussianLaw hE.hasGaussianLaw).map (A.prod B)
  have hI : IndepFun S R P := hG.indepFun_of_covariance_eq_zero hSR
  have hG' : HasGaussianLaw R P := hG.snd
  have hM : (∫ ω, R ω ∂P)=0 := by
    have hx0 := hX.integral_eq.trans integral_id_gaussianReal
    have he0 := hE.integral_eq.trans integral_id_gaussianReal
    have hs0 : (∫ ω, S ω ∂P)=0 := by
      change (∫ ω, X ω+E ω ∂P)=0
      rw [integral_add (hX2.integrable (by norm_num)) (hE2.integrable (by norm_num)),hx0,he0,add_zero]
    change (∫ ω, X ω-k*S ω ∂P)=0
    rw [integral_sub (hX2.integrable (by norm_num)) ((hS2.const_mul k).integrable (by norm_num)),
      integral_const_mul,hx0,hs0,mul_zero,sub_zero]
  have hrLaw : P.map R=gaussianReal 0 (((v:ℝ)*u/((v:ℝ)+u)).toNNReal) := by
    rw [hG'.map_eq_gaussianReal,hM,hVR]
  have hcond := condDistrib_eq_shiftKernel_of_independent_residual S R X hS hR hx
    (fun y => k*y) (by fun_prop) hI (fun ω => by change X ω=k*S ω+(X ω-k*S ω); ring)
  filter_upwards [hcond] with y hy
  rw [hy,regressionShiftKernel_apply,hrLaw,gaussianReal_map_const_add,zero_add]

/-- At time zero the additive measurement noise gives the forward kernel,
and Gaussian regression gives the actual posterior kernel. -/
theorem kalman_exam_initial_conditional_laws
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W : ℕ → Ω → ℝ) (hmV : Measurable (V 0)) (hmW : Measurable (W 0))
    (hind : IndepFun (fun ω n => V n ω) (fun ω n => W n ω) P)
    (hV : HasLaw (V 0) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : HasLaw (W 0) (gaussianReal 0 (σ^2).toNNReal) P) :
    let X := gaussianARFromInnovations a W 0
    let Y := kalmanExamObservation a V W 0
    (condDistrib Y X P =ᵐ[P.map X] fun x => gaussianReal x (τ^2).toNNReal) ∧
      (condDistrib X Y P =ᵐ[P.map Y] fun y =>
        gaussianReal (σ^2/(σ^2+τ^2)*y) (σ^2*τ^2/(σ^2+τ^2)).toNNReal) := by
  intro X Y
  have hi : IndepFun (W 0) (V 0) P := (hind.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).symm
  have hmeas : Measurable Y := hmW.add hmV
  constructor
  · have hc := condDistrib_eq_shiftKernel_of_independent_residual X (V 0) Y hmW hmV hmeas
      id measurable_id hi (fun _ => rfl)
    filter_upwards [hc] with x hh
    rw [hh,regressionShiftKernel_apply,hV.map_eq,gaussianReal_map_const_add,zero_add,id_eq]
  · have hc := kalman_centered_sum_conditional_law P (W 0) (V 0) hmW hmV hi _ _ hW hV
    change condDistrib (W 0) (W 0+V 0) P =ᵐ[P.map (W 0+V 0)] _
    simpa only [Real.coe_toNNReal _ (sq_nonneg _)] using hc

end ProSto.Gaussian
