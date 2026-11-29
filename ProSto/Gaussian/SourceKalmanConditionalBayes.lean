import ProSto.Gaussian.SourceKalmanInitialConditionalLaws

/-! The scalar normal Bayes update with an arbitrary observed history.
Both inputs and the conclusion refer to the original conditional laws. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

/-- A conditional Gaussian translation with fixed variance is equivalent in
the forward direction to an independent centered Gaussian residual. -/
theorem kalman_gaussian_residual_of_conditional_law
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X : Ω → ℝ) (m : H → ℝ) (v : ℝ≥0)
    (hT : Measurable T) (hX : Measurable X) (hm : Measurable m)
    (h : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) :
    let Z := fun ω => X ω-m (T ω)
    IndepFun T Z P ∧ HasLaw Z (gaussianReal 0 v) P := by
  intro Z
  let sub (p : H × ℝ) := (p.1,p.2-m p.1)
  have msub : Measurable sub := measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))
  have hZ : Measurable Z := hX.sub (hm.comp hT)
  have hj : P.map (fun ω => (T ω,Z ω))=(P.map T).prod (gaussianReal 0 v) := by
    change P.map (sub ∘ fun ω => (T ω,X ω)) = _
    rw [← Measure.map_map msub (hT.prodMk hX),← compProd_map_condDistrib hT.aemeasurable hX.aemeasurable]
    ext s hs
    rw [Measure.map_apply msub hs,Measure.compProd_apply (msub hs),Measure.prod_apply hs]
    apply lintegral_congr_ae
    filter_upwards [h] with t ht
    rw [ht,show gaussianReal (m t) v = (gaussianReal 0 v).map (fun z => m t+z) by
      rw [gaussianReal_map_const_add,zero_add]]
    rw [Measure.map_apply (by fun_prop) ((msub hs).preimage measurable_prodMk_left)]
    congr 1
    ext x
    simp [sub,Set.preimage]
  haveI : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hmap : P.map Z=gaussianReal 0 v := by
    simpa only [Measure.snd_map_prodMk hT hZ,Measure.snd_prod] using congrArg Measure.snd hj
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hZ.aemeasurable).mpr
    (hmap ▸ hj),⟨hZ.aemeasurable,hmap⟩⟩

/-- A variable independent of the second variable also remains independent of the
pair formed with a fresh third variable independent of the first two jointly. -/
theorem kalman_independent_history_and_noise_pair
    {Ω E F J : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace J]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → E} {B : Ω → F} {C : Ω → J}
    (ma : Measurable A) (mb : Measurable B) (mc : Measurable C)
    (hab : IndepFun A B P) (hj : IndepFun (fun ω => (A ω,B ω)) C P) :
    IndepFun A (fun ω => (B ω,C ω)) P := by
  have hbc : IndepFun B C P := hj.comp measurable_snd measurable_id
  have h := hj.map_prod_eq_prod_map_map (ma.prodMk mb).aemeasurable mc.aemeasurable
  rw [hab.map_prod_eq_prod_map_map ma.aemeasurable mb.aemeasurable] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map ma.aemeasurable (mb.prodMk mc).aemeasurable,
    hbc.map_prod_eq_prod_map_map mb.aemeasurable mc.aemeasurable]
  have ha := congrArg (Measure.map (MeasurableEquiv.prodAssoc : (E × F) × J ≃ᵐ E × F × J)) h
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ma.prodMk mb).prodMk mc),Measure.prodAssoc_prod] at ha
  exact ha

/-- Given the two Gaussian conditional kernels in the question, Bayes'
updated law is Gaussian with gain v/(v+u). The variance form works also
at the singular boundaries; the all-zero case is interpreted on support. -/
theorem kalman_conditional_gaussian_bayes
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ) (v u : ℝ≥0)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
        fun p => gaussianReal p.2 u) :
    let k := (v:ℝ)/((v:ℝ)+u)
    condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))]
      fun p => gaussianReal (m p.1+k*(p.2-m p.1)) (((v:ℝ)*u/((v:ℝ)+u)).toNNReal) := by
  intro k
  let Z := fun ω => X ω-m (T ω)
  let E := fun ω => Y ω-X ω
  let S := Z+E
  let R := fun ω => Z ω-k*S ω
  have mz : Measurable Z := hX.sub (hm.comp hT)
  have me : Measurable E := hY.sub hX
  have ms : Measurable S := mz.add me
  have mr : Measurable R := mz.sub (measurable_const.mul ms)
  have ⟨htz,hz⟩ := kalman_gaussian_residual_of_conditional_law P T X m v hT hX hm hprior
  have ⟨hte,he⟩ := kalman_gaussian_residual_of_conditional_law P (fun ω => (T ω,X ω)) Y Prod.snd u
    (hT.prodMk hX) hY measurable_snd hlik
  have htze : IndepFun (fun ω => (T ω,Z ω)) E P := hte.comp
    (measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))) measurable_id
  have hze : IndepFun Z E P := htze.comp measurable_snd measurable_id
  have ht : IndepFun T (fun ω => (Z ω,E ω)) P := kalman_independent_history_and_noise_pair hT mz me htz htze
  have hs := kalman_centered_sum_conditional_law P Z E mz me hze v u hz he
  have ⟨hsr,hr⟩ := kalman_gaussian_residual_of_conditional_law P S Z (fun s => k*s)
    (((v:ℝ)*u/((v:ℝ)+u)).toNNReal) ms mz (measurable_const.mul measurable_id) hs
  have hrst : IndepFun (fun ω => (R ω,S ω)) T P := ht.symm.comp
    ((measurable_fst.sub (measurable_const.mul (measurable_fst.add measurable_snd))).prodMk
      (measurable_fst.add measurable_snd)) measurable_id
  have hrpair : IndepFun R (fun ω => (S ω,T ω)) P := kalman_independent_history_and_noise_pair mr ms hT hsr.symm hrst
  have htY : IndepFun (fun ω => (T ω,Y ω)) R P := by
    let addMean (p : ℝ × H) := (p.2,m p.2+p.1)
    have ham : Measurable addMean := measurable_snd.prodMk ((hm.comp measurable_snd).add measurable_fst)
    have h := hrpair.symm.comp ham measurable_id
    have eq : (fun ω => addMean (S ω,T ω)) = fun ω => (T ω,Y ω) := by
      funext ω
      refine Prod.ext ?_ ?_
      · rfl
      change m (T ω) + (X ω-m (T ω)+(Y ω-X ω)) = Y ω
      ring
    exact eq ▸ h
  let pred (p : H × ℝ) := m p.1+k*(p.2-m p.1)
  have mp : Measurable pred := (hm.comp measurable_fst).add
    (measurable_const.mul (measurable_snd.sub (hm.comp measurable_fst)))
  have hc := condDistrib_eq_shiftKernel_of_independent_residual (fun ω => (T ω,Y ω)) R X
    (hT.prodMk hY) mr hX pred mp htY (fun ω => by
      change X ω = m (T ω)+k*(Y ω-m (T ω))+(X ω-m (T ω)-k*(X ω-m (T ω)+(Y ω-X ω)))
      ring)
  filter_upwards [hc] with p hp
  rw [hp,regressionShiftKernel_apply,hr.map_eq,gaussianReal_map_const_add,zero_add]

/-- For strictly positive conditional prior and observation variances the
posterior kernel has the literal precision and mean displayed in the exam. -/
theorem kalman_conditional_gaussian_precision
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ) (v u : ℝ≥0)
    (hv : 0<v) (hu : 0<u) (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
        fun p => gaussianReal p.2 u) :
    let r : ℝ := ((v:ℝ)⁻¹+(u:ℝ)⁻¹)⁻¹
    condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))]
      fun p => gaussianReal (r*(m p.1/v+p.2/u)) r.toNNReal := by
  intro r
  have hv' : 0 < (v:ℝ) := hv
  have hu' : 0 < (u:ℝ) := hu
  have hs : 0 < (v:ℝ)+u := by positivity
  have hr : r = (v:ℝ)*u/((v:ℝ)+u) := by
    dsimp [r]
    field_simp
    <;> ring
  filter_upwards [kalman_conditional_gaussian_bayes P T X Y m v u hT hX hY hm hprior hlik] with p hp
  rw [hp,hr]
  congr 1
  field_simp
  <;> ring

end ProSto.Gaussian
