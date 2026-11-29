import ProSto.Gaussian.SourceKalmanInitialConditionalLaws

/-! A first-step counterexample to the printed scalar Kalman variance update.
The observation history comprises both observations from the original model. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Gaussian

private def kalmanFourForm (b : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i, b i • ContinuousLinearMap.proj i

private lemma four_form_apply (b z : Fin 4 → ℝ) : kalmanFourForm b z = ∑ i, b i*z i := by
  simp [kalmanFourForm]

/-- For a=2 and unit state and observation variances, the actual posterior
at time one has variance 3/4 and mean (Y₀+3Y₁)/4. This holds on every
original space carrying the two independent standard-Gaussian iid streams. -/
theorem kalman_exam_actual_first_update
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V W : ℕ → Ω → ℝ) (hmV : ∀ n, Measurable (V n)) (hmW : ∀ n, Measurable (W n))
    (hVi : iIndepFun V P) (hWi : iIndepFun W P)
    (hind : IndepFun (fun ω n => V n ω) (fun ω n => W n ω) P)
    (hV : ∀ n, HasLaw (V n) (gaussianReal 0 1) P)
    (hW : ∀ n, HasLaw (W n) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations 2 W
    let Y := kalmanExamObservation 2 V W
    let H := fun ω => (Y 0 ω,Y 1 ω)
    (condDistrib (X 0) (Y 0) P =ᵐ[P.map (Y 0)] fun y => gaussianReal (y/2) (1/2)) ∧
    (condDistrib (X 1) H P =ᵐ[P.map H] fun y => gaussianReal ((y.1+3*y.2)/4) (3/4)) := by
  intro X Y H
  constructor
  · have hi := (kalman_exam_initial_conditional_laws P 2 1 1 V W (hmV 0) (hmW 0) hind
      (by simpa using hV 0) (by simpa using hW 0)).2
    filter_upwards [hi] with y hy
    rw [hy]
    congr 1
    · ring
    · apply NNReal.eq
      norm_num [Real.coe_toNNReal]
  let Z : Fin 4 → Ω → ℝ := ![W 0,V 0,W 1,V 1]
  have hz (i : Fin 4) : HasLaw (Z i) (gaussianReal 0 1) P := by fin_cases i <;> first | exact hV _ | exact hW _
  have hm (i : Fin 4) : Measurable (Z i) := by fin_cases i <;> first | exact hmV _ | exact hmW _
  have h2 (i : Fin 4) := (hz i).memLp (memLp_id_gaussianReal 2)
  have hcov (i j : Fin 4) : cov[Z i,Z j;P] = if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl,covariance_self (hm _).aemeasurable,(hz i).variance_eq,variance_id_gaussianReal]
      norm_num
    rw [ite_eq_right h]
    apply IndepFun.covariance_eq_zero _ (h2 i) (h2 j)
    have hVW (n k : ℕ) : IndepFun (V n) (W k) P := hind.comp (measurable_pi_apply n) (measurable_pi_apply k)
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact hVW _ _
      | exact (hVW _ _).symm
      | exact hVi.indepFun (by decide : (0:ℕ) ≠ 1)
      | exact hVi.indepFun (by decide : (1:ℕ) ≠ 0)
      | exact hWi.indepFun (by decide : (0:ℕ) ≠ 1)
      | exact hWi.indepFun (by decide : (1:ℕ) ≠ 0)
  let z := fun ω i => Z i ω
  let Q := (Fin 2 → ℝ) × (Fin 2 → ℝ)
  let C (k : Fin 2) : Q →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ _ _)
  let D (k : Fin 2) : Q →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)
  let reorder := ContinuousLinearMap.pi ![D 0,C 0,D 1,C 1]
  have hG : HasGaussianLaw z P := by
    have g := (kalman_exam_joint_state_observation_gaussian P 2 1 1 V W hVi hWi hind
      (by simpa using hV) (by simpa using hW) 1).1.map reorder
    apply g.congr
    filter_upwards with ω
    funext i
    fin_cases i <;> rfl
  let A : Fin 2 → Fin 4 → ℝ := ![![1,1,0,0],![2,0,1,1]]
  let b : Fin 4 → ℝ := ![1/4,-1/4,1/4,-3/4]
  let F (c : Fin 4 → ℝ) (ω : Ω) := kalmanFourForm c (z ω)
  have hF (c : Fin 4 → ℝ) : Measurable (F c) :=
    (kalmanFourForm c).continuous.measurable.comp (Measurable.of_eval hm)
  have hc (u v : Fin 4 → ℝ) : cov[F u,F v;P] = ∑ i, u i * v i := by
    change cov[fun ω => kalmanFourForm u (z ω), fun ω => kalmanFourForm v (z ω); P] = _
    simp_rw [four_form_apply]
    rw [covariance_fun_sum_fun_sum (fun i => (h2 i).const_mul _) (fun i => (h2 i).const_mul _)]
    simp_rw [covariance_const_mul_left,covariance_const_mul_right,hcov]
    simp [mul_ite]
  have hInd : IndepFun (fun ω i => F (A i) ω) (F b) P := by
    let L := (ContinuousLinearMap.pi (fun i => kalmanFourForm (A i))).prod
      (ContinuousLinearMap.pi (fun _ : Fin 1 => kalmanFourForm b))
    have hg : HasGaussianLaw (fun ω => (fun i => F (A i) ω, fun _ : Fin 1 => F b ω)) P := hG.map L
    have hi := hg.indepFun_of_covariance_eval (fun i (_ : Fin 1) => by
      change cov[F (A i),F b;P] = 0
      rw [hc]; fin_cases i <;> norm_num [A,b,Fin.sum_univ_succ])
    exact hi.comp measurable_id (measurable_pi_apply (0 : Fin 1))
  have ha : H = fun ω => (F (A 0) ω,F (A 1) ω) := by
    funext ω
    ext <;> norm_num [H,Y,kalmanExamObservation,gaussianARFromInnovations,F,four_form_apply,
      z,Z,A,Fin.sum_univ_succ,add_assoc]
  have hHist : Measurable H := ha ▸ (hF (A 0)).prodMk (hF (A 1))
  have hHR : IndepFun H (F b) P := by
    rw [ha]
    exact hInd.comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply 1)) measurable_id
  have hmean : (∫ ω, F b ω ∂P)=0 := by
    change (∫ ω, kalmanFourForm b (z ω) ∂P)=0
    simp_rw [four_form_apply]
    rw [integral_finsetSum _ (fun i _ => ((h2 i).const_mul _).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul]
    change b i * (∫ ω, Z i ω ∂P) = 0
    rw [(hz i).integral_eq,integral_id_gaussianReal,mul_zero]
  have hvar : Var[F b;P]=3/4 := by
    rw [← covariance_self (hF b).aemeasurable,hc]
    norm_num [b,Fin.sum_univ_succ]
  have hR : P.map (F b) = gaussianReal 0 (3/4) := by
    have hgR : HasGaussianLaw (F b) P := hG.map (kalmanFourForm b)
    rw [hgR.map_eq_gaussianReal]
    change gaussianReal (∫ ω, F b ω ∂P) (Var[F b;P]).toNNReal = _
    rw [hmean,hvar]
    congr 1
    apply NNReal.eq
    norm_num [Real.coe_toNNReal]
  let pred := fun y : ℝ × ℝ => (y.1+3*y.2)/4
  have hu := condDistrib_eq_shiftKernel_of_independent_residual H (F b) (X 1) hHist (hF b)
    (by change Measurable (fun ω => 2*W 0 ω+W 1 ω); fun_prop) pred (by dsimp [pred]; fun_prop) hHR
    (fun ω => by
      change 2*W 0 ω+W 1 ω = pred (H ω)+F b ω
      rw [ha]
      norm_num [pred,F,four_form_apply,A,b,z,Z,Fin.sum_univ_succ]
      <;> ring)
  filter_upwards [hu] with y hy
  rw [hy,regressionShiftKernel_apply,hR,gaussianReal_map_const_add,zero_add]

/-- Substituting the verified initial posterior into the literal source
numerator gives 1/2; the squared-coefficient correction gives 3/4. -/
theorem kalman_first_variance_missing_square :
    let a : ℝ := 2
    let α : ℝ := 1/2
    let u : ℝ := 1
    let v : ℝ := 1
    (a*u*α+v*u)/(a^2*α+v+u)=1/2 ∧
      (a^2*u*α+v*u)/(a^2*α+v+u)=3/4 ∧ (1/2 : ℝ) ≠ 3/4 := by norm_num

/-- In the canonical infinite-product model the printed one-step variance
gives an incorrect conditional distribution for almost every observation
history, regardless of which posterior mean is used. -/
theorem kalman_printed_first_update_counterexample :
    let G := gaussianReal 0 1
    let P := (Measure.infinitePi (fun _ : ℕ => G)).prod (Measure.infinitePi (fun _ : ℕ => G))
    let V := fun n (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.1 n
    let W := fun n (ω : (ℕ → ℝ) × (ℕ → ℝ)) => ω.2 n
    let X := gaussianARFromInnovations 2 W
    let Y := kalmanExamObservation 2 V W
    let H := fun ω => (Y 0 ω,Y 1 ω)
    let wrong : ℝ := (2*1*(1/2)+1*1)/(2^2*(1/2)+1+1)
    (∀ᵐ y ∂P.map H, ∀ m : ℝ, condDistrib (X 1) H P y ≠ gaussianReal m wrong.toNNReal) := by
  intro G P V W X Y H wrong
  have ⟨_,hVi,hWi,hi,hV,hW⟩ := kalman_exam_noise_realization 1 1
  have h := (kalman_exam_actual_first_update P V W (fun n => (measurable_pi_apply n).comp measurable_fst)
    (fun n => (measurable_pi_apply n).comp measurable_snd)
    (by simpa [P,G,V] using hVi) (by simpa [P,G,W] using hWi)
    (by simpa [P,G,V,W] using hi) (by simpa [P,G,V] using hV)
    (by simpa [P,G,W] using hW)).2
  filter_upwards [h] with y hy
  intro m hwrong
  have hfalse := congrArg (fun Q : Measure ℝ => Var[id;Q]) (hy.symm.trans hwrong)
  norm_num [variance_id_gaussianReal,wrong,Real.coe_toNNReal] at hfalse

/-- Writing the predicted variance as a²α+σ² gives the corrected squared
coefficient when the fraction is expanded, including zero parameters.
For positive predicted and observation variances its reciprocal agrees
with the source precision update. -/
theorem kalman_corrected_variance_expansion (a α σ τ : ℝ) :
    let d := a^2*α+σ^2
    d*τ^2/(d+τ^2) = (a^2*τ^2*α+σ^2*τ^2)/(a^2*α+σ^2+τ^2) ∧
      (0<d → 0<τ^2 → (d*τ^2/(d+τ^2))⁻¹ = d⁻¹+(τ^2)⁻¹) := by
  intro d
  constructor
  · dsimp [d]
    ring
  · intro hd ht
    have hsum : d+τ^2≠0 := ne_of_gt (by linarith)
    have hτ : τ ≠ 0 := by rintro rfl; norm_num at ht
    field_simp [ne_of_gt hd,ne_of_gt ht,hsum,hτ]
    <;> ring

end ProSto.Gaussian
