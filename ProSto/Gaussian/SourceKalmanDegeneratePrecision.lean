import ProSto.Gaussian.SourceKalmanInitialConditionalLaws

/-! The two singular branches of the scalar Kalman Bayes update and a
counterexample to using the printed precision formula with totalized inverses. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem ae_eq_of_dirac_conditional {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → H} {X : Ω → ℝ} {m : H → ℝ}
    (hT : Measurable T) (hX : Measurable X) (hm : Measurable m)
    (hc : condDistrib X T P =ᵐ[P.map T] fun t => Measure.dirac (m t)) :
    X =ᵐ[P] m ∘ T := by
  have hg : MeasurableSet {p : H × ℝ | p.2 = m p.1} :=
    measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)
  have h : ∀ᵐ p ∂(P.map T ⊗ₘ condDistrib X T P), p.2 = m p.1 := by
    apply (Measure.ae_compProd_iff hg).mpr
    filter_upwards [hc] with t ht
    rw [ht]
    simp
  rw [compProd_map_condDistrib hT.aemeasurable hX.aemeasurable] at h
  exact ae_of_ae_map (hT.prodMk hX).aemeasurable h

private theorem cond_law_ae_function {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → H} {X : Ω → ℝ} {m : H → ℝ}
    (hT : Measurable T) (hm : Measurable m) (heq : X =ᵐ[P] m ∘ T) :
    condDistrib X T P =ᵐ[P.map T] fun t => Measure.dirac (m t) := by
  rw [condDistrib_congr_left heq]
  exact (condDistrib_comp_self hT.aemeasurable hm).mono fun t ht =>
    ht.trans (Kernel.deterministic_apply _ _)

/-- A prior with zero conditional variance stays the known value after observing Y. -/
theorem kalman_conditional_zero_prior
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ)
    (hT : Measurable T) (hm : Measurable m) (hX : Measurable X) (hY : Measurable Y)
    (hc : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) 0) :
    condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))]
      fun p => Measure.dirac (m p.1) := by
  apply cond_law_ae_function (hT.prodMk hY) (hm.comp measurable_fst)
  change X =ᵐ[P] m ∘ T
  exact ae_eq_of_dirac_conditional hT hX hm (by simpa only [gaussianReal_zero_var] using hc)

/-- With noiseless observations, X is observed exactly even given a previous history. -/
theorem kalman_conditional_zero_observation_variance
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y)
    (hc : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
      fun p => gaussianReal p.2 0) :
    condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))]
      fun p => Measure.dirac p.2 := by
  apply cond_law_ae_function (hT.prodMk hY) measurable_snd
  exact (ae_eq_of_dirac_conditional (hT.prodMk hX) hY measurable_snd
    (by simpa only [gaussianReal_zero_var] using hc)).symm

/-- On the standard normal space take constant history and X=0, and observe Y=id.
The hypotheses of the exercise hold with γ²=0 and δ²=1. The totalized
precision formula assigns variance one while the actual posterior is Dirac. -/
theorem kalman_printed_precision_counterexample :
    let P := gaussianReal 0 1
    let T := fun _ : ℝ => (0 : ℝ)
    let X := fun _ : ℝ => (0 : ℝ)
    let Y := id (α := ℝ)
    let r : ℝ := (1 / (0 : ℝ) + 1 / (1 : ℝ))⁻¹
    HasGaussianLaw (fun ω => (X ω,T ω)) P ∧
    (condDistrib X T P =ᵐ[P.map T] fun _ => gaussianReal 0 0) ∧
    (condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
      fun p => gaussianReal p.2 1) ∧
    (∀ᵐ p ∂P.map (fun ω => (T ω,Y ω)), condDistrib X (fun ω => (T ω,Y ω)) P p ≠
      gaussianReal (r*(0/0+p.2/1)) r.toNNReal) := by
  intro P T X Y r
  have ht : Measurable T := measurable_const
  have hx : Measurable X := measurable_const
  have hh : Measurable (fun ω => (T ω,X ω)) := ht.prodMk hx
  have hp : condDistrib X T P =ᵐ[P.map T] fun _ => gaussianReal 0 0 := by
    simpa only [gaussianReal_zero_var] using
      (cond_law_ae_function (P := P) (X := X) ht (measurable_const (a := (0:ℝ))) Filter.EventuallyEq.rfl)
  refine ⟨?_,hp,?_,?_⟩
  · exact (IsGaussian.hasGaussianLaw_id (μ := P)).map (0 : ℝ →L[ℝ] ℝ × ℝ)
  · have hobs := condDistrib_eq_shiftKernel_of_independent_residual (fun ω => (T ω,X ω)) Y Y
      hh measurable_id measurable_id Prod.snd measurable_snd
      (indepFun_const_left (μ := P) ((0,0) : ℝ × ℝ) Y) (fun ω => (zero_add ω).symm)
    filter_upwards [hobs] with p h
    simpa [regressionShiftKernel_apply,P,Y,gaussianReal_map_const_add] using h
  · have hzero := kalman_conditional_zero_prior T X Y (fun _ => 0) ht measurable_const hx measurable_id hp
    filter_upwards [hzero] with p h
    rw [h]
    intro heq
    have hv := congrArg (fun Q : Measure ℝ => Var[id; Q]) heq
    simpa [r,variance_id_gaussianReal] using hv

end ProSto.Gaussian
