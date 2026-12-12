import ProSto.Gaussian.SourceKalmanConditionalBayes
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Conditional-density proof of the original scalar Gaussian Bayes formula.
History uses its true marginal as a reference, so singular histories are allowed. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem measurable_gaussianPDF_comp {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    {w : α → ℝ≥0} {b : α → ℝ} (ha : Measurable a) (hw : Measurable w) (hb : Measurable b) :
    Measurable (fun p => gaussianPDF (a p) (w p) (b p)) := by
  have h := measurable_uncurry_gaussianPDF.comp (ha.prodMk (hw.prodMk hb))
  exact h

/-- Completing the square with the three true Gaussian density constants.
The denominator is the marginal density of the new measurement. -/
theorem kalman_gaussian_pdf_bayes_identity (m y x : ℝ) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u) :
    let d := v+u
    let r := v*u/d
    let pm := m+(v:ℝ)/(d:ℝ)*(y-m)
    gaussianPDFReal pm r x =
      gaussianPDFReal x u y * gaussianPDFReal m v x / gaussianPDFReal m d y := by
  intro d r pm
  have hv' : 0<(v:ℝ) := hv
  have hu' : 0<(u:ℝ) := hu
  have hd : (d:ℝ)=(v:ℝ)+u := rfl
  have hd' : 0<(d:ℝ) := by rw [hd]; positivity
  have hr : (r:ℝ)=(v:ℝ)*u/(d:ℝ) := by simp [r]
  have hr' : 0<(r:ℝ) := by rw [hr]; positivity
  have he : -(x-pm)^2/(2*(r:ℝ)) =
      -(y-x)^2/(2*(u:ℝ)) + -(x-m)^2/(2*(v:ℝ)) - (-(y-m)^2/(2*(d:ℝ))) := by
    dsimp [pm]
    rw [hr,hd]
    have hsum : 0<(v:ℝ)+u := by positivity
    field_simp
    <;> ring
  have hs : Real.sqrt (2*Real.pi*(r:ℝ))*Real.sqrt (2*Real.pi*(d:ℝ)) =
      Real.sqrt (2*Real.pi*(u:ℝ))*Real.sqrt (2*Real.pi*(v:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),hr]
    congr 1
    field_simp
    <;> ring
  have hc : (Real.sqrt (2*Real.pi*(r:ℝ)))⁻¹ =
      (Real.sqrt (2*Real.pi*(u:ℝ)))⁻¹ * (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ /
       (Real.sqrt (2*Real.pi*(d:ℝ)))⁻¹ := by
    field_simp
    nlinarith [hs]
  rw [gaussianPDFReal,gaussianPDFReal,gaussianPDFReal,gaussianPDFReal,he,Real.exp_sub,Real.exp_add,hc]
  ring

/-- The joint law of an arbitrary history and a variable specified by a
positive-variance Gaussian conditional kernel has this actual density
relative to the history marginal times Lebesgue measure. -/
theorem kalman_conditional_iff_joint_density
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X : Ω → ℝ) (m : H → ℝ) (v : ℝ≥0) (hv : v≠0)
    (hT : Measurable T) (hX : Measurable X) (hm : Measurable m) :
    (condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) ↔
    P.map (fun ω => (T ω,X ω)) = ((P.map T).prod volume).withDensity (fun p => gaussianPDF (m p.1) v p.2) := by
  let f (t : H) (x : ℝ) := gaussianPDF (m t) v x
  have mf : Measurable (Function.uncurry f) := measurable_gaussianPDF_comp
    (hm.comp measurable_fst) measurable_const measurable_snd
  let K := (Kernel.const H (volume : Measure ℝ)).withDensity f
  have hk (t : H) : K t = gaussianReal (m t) v := by
    rw [gaussianReal_of_var_ne_zero _ hv]
    exact Kernel.withDensity_apply _ mf t
  have : IsMarkovKernel K := ⟨fun t => hk t ▸ inferInstance⟩
  have hj : P.map T ⊗ₘ K = ((P.map T).prod volume).withDensity (fun p => gaussianPDF (m p.1) v p.2) := by
    rw [show P.map T ⊗ₘ K = _ from Measure.compProd_withDensity (κ := Kernel.const H (volume : Measure ℝ)) mf,
      Measure.compProd_const]
  rw [← hj,← condDistrib_ae_eq_iff_measure_eq_compProd hT.aemeasurable hX.aemeasurable]
  exact ⟨fun h => h.mono fun t ht => ht.trans (hk t).symm,fun h => h.mono fun t ht => ht.trans (hk t)⟩

/-- Three original joint densities supplied by the source conditional
priors and likelihoods. The common history-marginal reference is retained
even when that history does not have an ordinary Lebesgue density. -/
theorem kalman_actual_density_factors
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
        fun p => gaussianReal p.2 u) :
    let ν := P.map T
    let d := v+u
    (P.map (fun ω => (T ω,X ω))=(ν.prod volume).withDensity (fun p => gaussianPDF (m p.1) v p.2)) ∧
    (P.map (fun ω => ((T ω,X ω),Y ω))=((ν.prod volume).prod volume).withDensity
      (fun p => gaussianPDF (m p.1.1) v p.1.2 * gaussianPDF p.1.2 u p.2)) ∧
    (P.map (fun ω => (T ω,Y ω))=(ν.prod volume).withDensity (fun p => gaussianPDF (m p.1) d p.2)) := by
  intro ν d
  have hpx := (kalman_conditional_iff_joint_density P T X m v hv.ne' hT hX hm).mp hprior
  have hxy := (kalman_conditional_iff_joint_density P (fun ω => (T ω,X ω)) Y Prod.snd u hu.ne' (hT.prodMk hX) hY measurable_snd).mp hlik
  have m1 : Measurable (fun p : H × ℝ => gaussianPDF (m p.1) v p.2) :=
    measurable_gaussianPDF_comp (hm.comp measurable_fst) measurable_const measurable_snd
  have m2 : Measurable (fun p : (H × ℝ) × ℝ => gaussianPDF p.1.2 u p.2) :=
    measurable_gaussianPDF_comp (measurable_snd.comp measurable_fst) measurable_const measurable_snd
  refine ⟨hpx,?_,?_⟩
  · rw [hxy,hpx,prod_withDensity_left m1]
    exact (withDensity_mul _ (show Measurable (fun z : (H × ℝ) × ℝ => gaussianPDF (m z.1.1) v z.1.2) from m1.comp measurable_fst) m2).symm
  · let Z := fun ω => X ω-m (T ω)
    let E := fun ω => Y ω-X ω
    have mz : Measurable Z := hX.sub (hm.comp hT)
    have me : Measurable E := hY.sub hX
    have ⟨htz,hz⟩ := kalman_gaussian_residual_of_conditional_law P T X m v hT hX hm hprior
    have ⟨hte,he⟩ := kalman_gaussian_residual_of_conditional_law P (fun ω => (T ω,X ω)) Y Prod.snd
      u (hT.prodMk hX) hY measurable_snd hlik
    have hj : IndepFun (fun ω => (T ω,Z ω)) E P := hte.comp
      (measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))) measurable_id
    have hez : IndepFun Z E P := hj.comp measurable_snd measurable_id
    have hts : IndepFun T (Z+E) P :=
      (kalman_independent_history_and_noise_pair hT mz me htz hj).comp measurable_id (measurable_fst.add measurable_snd)
    have hsl : P.map (Z+E)=gaussianReal 0 d := by
      simpa only [add_zero] using gaussianReal_add_gaussianReal_of_indepFun hez hz he
    have hc := condDistrib_eq_shiftKernel_of_independent_residual T (Z+E) Y hT (mz.add me) hY m hm hts
      (fun ω => by change Y ω=m (T ω)+(X ω-m (T ω)+(Y ω-X ω)); ring)
    apply (kalman_conditional_iff_joint_density P T Y m d (by dsimp [d]; positivity) hT hY hm).mp
    filter_upwards [hc] with t ht
    rw [ht,regressionShiftKernel_apply,hsl,gaussianReal_map_const_add,zero_add]

/-- The unnormalized product integrates to the positive measurement
density, so this factor can equivalently be recovered by normalization. -/
theorem kalman_density_normalization (m y : ℝ) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u) :
    (∫ x : ℝ, gaussianPDFReal x u y * gaussianPDFReal m v x) = gaussianPDFReal m (v+u) y := by
  let r := v*u/(v+u)
  let pm := m+(v:ℝ)/(v+u:ℝ≥0)*(y-m)
  have hr : r≠0 := by dsimp [r]; positivity
  have hden := (gaussianPDFReal_pos m (v+u) y (by positivity)).ne'
  have hf (x : ℝ) : gaussianPDFReal x u y * gaussianPDFReal m v x = gaussianPDFReal pm r x * gaussianPDFReal m (v+u) y :=
    ((eq_div_iff hden).mp (kalman_gaussian_pdf_bayes_identity m y x v u hv hu)).symm
  simp_rw [hf,integral_mul_const,integral_gaussianPDFReal_eq_one _ hr,one_mul]

private theorem swap_last_two_density {H : Type*} [MeasurableSpace H]
    (ν : Measure H) [SFinite ν] (f : (H × ℝ) × ℝ → ℝ≥0∞) (hf : Measurable f) :
    let M := (ν.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)
    let swap := fun z : (H × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)
    (M.withDensity f).map swap=M.withDensity (f ∘ swap) := by
  intro M swap
  have hmp : MeasurePreserving swap M M :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν volume volume)).comp
      (((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume))).comp
        (measurePreserving_prodAssoc ν volume volume))
  ext s hs
  rw [Measure.map_apply hmp.measurable hs,withDensity_apply _ (hmp.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (hmp.measurable hs),← lintegral_indicator hs]
  calc
    _ = ∫⁻ z, (s.indicator (f ∘ swap)) (swap z) ∂M := by
      apply lintegral_congr
      intro z
      by_cases hz : swap z ∈ s <;> simp [Set.indicator,Set.mem_preimage,hz,swap,Function.comp_def] at *
    _ = _ := by rw [← lintegral_map ((hf.comp hmp.measurable).indicator hs) hmp.measurable,hmp.map_eq]

/-- A derivation by density disintegration: factor the original joint law,
divide by the measurement marginal, complete the square, and identify the
posterior through the conditional-kernel uniqueness criterion. -/
theorem kalman_posterior_by_density
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
      fun p => gaussianReal p.2 u) :
    let d := v+u
    let r := v*u/d
    let pm (p : H × ℝ) := m p.1+(v:ℝ)/(d:ℝ)*(p.2-m p.1)
    condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))] fun p => gaussianReal (pm p) r := by
  intro d r pm
  let ν := P.map T
  let pX (z : H × ℝ) := gaussianPDF (m z.1) v z.2
  let pY (z : H × ℝ) := gaussianPDF (m z.1) d z.2
  let LH (z : (H × ℝ) × ℝ) := gaussianPDF z.1.2 u z.2
  let f (z : (H × ℝ) × ℝ) := pX z.1*LH z
  let post (z : (H × ℝ) × ℝ) := gaussianPDF (pm z.1) r z.2
  have mpm : Measurable pm := (hm.comp measurable_fst).add (measurable_const.mul (measurable_snd.sub (hm.comp measurable_fst)))
  have mX : Measurable pX := measurable_gaussianPDF_comp (hm.comp measurable_fst) measurable_const measurable_snd
  have mY : Measurable pY := measurable_gaussianPDF_comp (hm.comp measurable_fst) measurable_const measurable_snd
  have mlh : Measurable LH := measurable_gaussianPDF_comp (measurable_snd.comp measurable_fst) measurable_const measurable_snd
  have mf : Measurable f := (mX.comp measurable_fst).mul mlh
  have mpost : Measurable post := measurable_gaussianPDF_comp (mpm.comp measurable_fst) measurable_const measurable_snd
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  obtain ⟨_,hj,hYLaw⟩ := kalman_actual_density_factors P T X Y m v u hv hu hT hX hY hm hprior hlik
  let swap := fun z : (H × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)
  have hswap : Measurable swap := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hr : r≠0 := by dsimp [r,d]; positivity
  apply (kalman_conditional_iff_joint_density P (fun ω => (T ω,Y ω)) X pm r hr (hT.prodMk hY) hX mpm).mpr
  change P.map (swap ∘ fun ω => ((T ω,X ω),Y ω))=(((P.map (fun ω => (T ω,Y ω))).prod volume).withDensity post)
  rw [← Measure.map_map hswap ((hT.prodMk hX).prodMk hY),hj,hYLaw]
  change (((ν.prod volume).prod volume).withDensity f).map swap=((ν.prod volume).withDensity pY |>.prod volume).withDensity post
  rw [swap_last_two_density ν f mf,prod_withDensity_left mY]
  have mpY : Measurable (fun p : (H × ℝ) × ℝ => pY p.1) := mY.comp measurable_fst
  trans ((ν.prod volume).prod volume).withDensity ((fun p : (H × ℝ) × ℝ => pY p.1)*post)
  · congr 1
    funext p
    let h := m p.1.1
    let x := p.2
    let y := p.1.2
    have hden := (gaussianPDFReal_pos h d y (by dsimp [d]; positivity)).ne'
    have hpdf := (eq_div_iff hden).mp (kalman_gaussian_pdf_bayes_identity h y x v u hv hu)
    change ENNReal.ofReal (gaussianPDFReal h v x) * ENNReal.ofReal (gaussianPDFReal x u y) =
      ENNReal.ofReal (gaussianPDFReal h d y) * ENNReal.ofReal (gaussianPDFReal (h+(v:ℝ)/(d:ℝ)*(y-h)) r x)
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
    exact congrArg ENNReal.ofReal (by linarith only [hpdf] : _)
  · exact withDensity_mul _ mpY mpost

/-- Every intermediate cancellation in the source display at points where
the density of the observed history is positive. Taking h=1 uses the
actual history marginal as reference. -/
theorem kalman_printed_density_ratios (h m x y : ℝ) (hh : 0<h) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u) :
    let A := gaussianPDFReal m v x
    let B := gaussianPDFReal x u y
    let D := gaussianPDFReal m (v+u) y
    let J := h*A*B
    let JX := h*A
    let JY := h*D
    let post := gaussianPDFReal (m+(v:ℝ)/(v+u:ℝ≥0)*(y-m)) (v*u/(v+u)) x
    post=J/JY ∧ J/JY= J/JX*(JX/JY) ∧ J/JY= J/JX*(JX/h)*(h/JY) ∧ J/JY=B*A/D := by
  intro A B D J JX JY post
  have hA : 0<A := gaussianPDFReal_pos _ _ _ hv.ne'
  have hD : 0<D := gaussianPDFReal_pos _ _ _ (by positivity)
  have he : post=B*A/D := kalman_gaussian_pdf_bayes_identity m y x v u hv hu
  rw [he]
  dsimp only [J,JX,JY]
  constructor
  · field_simp
    <;> ring
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

/-- Both scalar conditional variances can be positive while the observation
history itself has no Lebesgue density. Here H=0, X and the measurement
noise are independent standard normals, and Y=X+noise on the product space. -/
theorem kalman_singular_history_density_obstruction :
    let G := gaussianReal 0 1
    let P := G.prod G
    let T := fun _ : ℝ × ℝ => (0:ℝ)
    let X := Prod.fst (α := ℝ) (β := ℝ)
    let Y := fun z : ℝ × ℝ => z.1+z.2
    HasGaussianLaw (fun ω => (X ω,T ω)) P ∧
      (condDistrib X T P =ᵐ[P.map T] fun _ => gaussianReal 0 1) ∧
      (condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))] fun q => gaussianReal q.2 1) ∧
      (¬∃ f : ℝ → ℝ≥0∞, P.map T=volume.withDensity f) := by
  intro G P T X Y
  have hx : HasLaw X G P := measurePreserving_fst.hasLaw
  have he : HasLaw (Prod.snd (α := ℝ) (β := ℝ)) G P := measurePreserving_snd.hasLaw
  have hi : IndepFun X (Prod.snd (α := ℝ) (β := ℝ)) P := indepFun_prod measurable_id measurable_id
  have ht : Measurable T := measurable_const
  refine ⟨hx.hasGaussianLaw.map ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)),?_,?_,?_⟩
  · have h := condDistrib_eq_shiftKernel_of_independent_residual T X X ht measurable_fst measurable_fst
      (fun _ => 0) measurable_const (indepFun_const_left (μ := P) (0:ℝ) X) (fun ω => (zero_add _).symm)
    filter_upwards [h] with t hh
    rw [hh,regressionShiftKernel_apply,hx.map_eq]
    simp [G]
  · have h := condDistrib_eq_shiftKernel_of_independent_residual (fun ω => (T ω,X ω))
      Prod.snd Y (ht.prodMk measurable_fst) measurable_snd (measurable_fst.add measurable_snd)
      Prod.snd measurable_snd (hi.comp (measurable_const.prodMk measurable_id) measurable_id) (fun _ => rfl)
    filter_upwards [h] with p hp
    rw [hp,regressionShiftKernel_apply,he.map_eq]
    simp [G,gaussianReal_map_const_add]
  · rintro ⟨f,hf⟩
    have hAC := withDensity_absolutelyContinuous (volume : Measure ℝ) f
    have hzero := hAC (show (volume : Measure ℝ) {(0:ℝ)}=0 by simp)
    rw [← hf] at hzero
    simpa [T,Measure.map_const] using hzero

/-- If the history also has a density h against a background measure, the
three unconditioned densities in the printed Bayes cancellation are the
actual joint densities and include the common factor h. -/
theorem kalman_dominated_history_joint_densities
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → H) (X Y : Ω → ℝ) (m : H → ℝ) (v u : ℝ≥0) (hv : 0<v) (hu : 0<u)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
      fun p => gaussianReal p.2 u)
    (μ : Measure H) [SFinite μ] (q : H → ℝ≥0∞) (hq : Measurable q) (hν : P.map T=μ.withDensity q) :
    (P.map (fun ω => (T ω,X ω))=(μ.prod volume).withDensity (fun p => q p.1*gaussianPDF (m p.1) v p.2)) ∧
    (P.map (fun ω => ((T ω,X ω),Y ω))=((μ.prod volume).prod volume).withDensity
      (fun p => q p.1.1*(gaussianPDF (m p.1.1) v p.1.2 * gaussianPDF p.1.2 u p.2))) ∧
    (P.map (fun ω => (T ω,Y ω))=(μ.prod volume).withDensity (fun p => q p.1*gaussianPDF (m p.1) (v+u) p.2)) := by
  obtain ⟨h1,h2,h3⟩ := kalman_actual_density_factors P T X Y m v u hv hu hT hX hY hm hprior hlik
  rw [hν] at h1 h2 h3
  have hq1 : Measurable (fun p : H × ℝ => q p.1) := hq.comp measurable_fst
  have hqp : Measurable (fun p : (H × ℝ) × ℝ => q p.1.1) := hq1.comp measurable_fst
  have hg (w : ℝ≥0) : Measurable (fun p : H × ℝ => gaussianPDF (m p.1) w p.2) :=
    measurable_gaussianPDF_comp (hm.comp measurable_fst) measurable_const measurable_snd
  have hgp : Measurable (fun p : (H × ℝ) × ℝ => gaussianPDF (m p.1.1) v p.1.2 * gaussianPDF p.1.2 u p.2) :=
    ((hg v).comp measurable_fst).mul (measurable_gaussianPDF_comp
      (measurable_snd.comp measurable_fst) measurable_const measurable_snd)
  constructor
  · rw [h1,prod_withDensity_left hq]
    exact (withDensity_mul _ hq1 (hg v)).symm
  constructor
  · rw [h2,prod_withDensity_left hq,prod_withDensity_left hq1]
    exact (withDensity_mul _ hqp hgp).symm
  · rw [h3,prod_withDensity_left hq]
    exact (withDensity_mul _ hq1 (hg (v+u))).symm

end ProSto.Gaussian
