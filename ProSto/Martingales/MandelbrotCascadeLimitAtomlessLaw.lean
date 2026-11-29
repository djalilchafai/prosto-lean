import ProSto.Martingales.MandelbrotCascadeAtomUpperBound
import ProSto.Martingales.MandelbrotCascadeLimitFunctional
import Mathlib.Probability.IdentDistribIndep

/-! The actual original-space cascade limit satisfies the probability-law
kernel. Its atomlessness is derived, not assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeSubtreeWeightedLimits_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (root : ℝ) :
    IndepFun (fun ω => W [false] ω * mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W false) root ω)
      (fun ω => W [true] ω * mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W true) root ω) P := by
  let S := fun b : Bool => {v : List Bool | ∃ u, v=b::u}
  have hd : Disjoint (S false) (S true) := by
    apply disjoint_left.mpr
    rintro v ⟨u,hu⟩ ⟨w,hw⟩
    exact Bool.false_ne_true (List.cons.inj (hu.symm.trans hw)).1
  have hTop (b : Bool) : Measurable[mandelbrotCascadeGeneratedSigma W (S b)] (W [b]) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le [b] (le_iSup_of_le ⟨[],rfl⟩ le_rfl)
  have hSub (b : Bool) := mandelbrotCascadeSubtreeLimit_measurable_generated W root b (S b)
    (fun v _ => ⟨v,rfl⟩)
  exact mandelbrotCascade_independent_generated_functionals P W hm hi (S false) (S true) hd
    _ _ ((hTop false).mul (hSub false)) ((hTop true).mul (hSub true))

theorem mandelbrotCascadeLimit_smoothing_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    P.map (mandelbrotCascadeLimit W root) = cascadeAtomAverageLaw
      (cascadeAtomProductLaw (P.map (W [false])) (P.map (mandelbrotCascadeLimit W root))) := by
  let L := mandelbrotCascadeLimit W root
  let A := mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W false) root
  let B := mandelbrotCascadeLimit (mandelbrotCascadeShiftWeights W true) root
  let U := fun ω => W [false] ω*A ω
  let V := fun ω => W [true] ω*B ω
  have hmA : Measurable A := mandelbrotCascadeLimit_measurable _ (fun v => hm (false::v)) root
  have hmB : Measurable B := mandelbrotCascadeLimit_measurable _ (fun v => hm (true::v)) root
  have hmU : Measurable U := (hm _).mul hmA
  have hmV : Measurable V := (hm _).mul hmB
  have hAL : IdentDistrib A L P P := mandelbrotCascadeSubtreeLimit_identDistrib P W hi
    (fun v w _ _ => heq v w) root false
  have hBL : IdentDistrib B L P P := mandelbrotCascadeSubtreeLimit_identDistrib P W hi
    (fun v w _ _ => heq v w) root true
  have htop := mandelbrotCascadeSubtreeLimits_independent_top_weights P W hm hi root
  have hWA : IndepFun (W [false]) A P := (htop.comp measurable_fst measurable_fst).symm
  have hWB : IndepFun (W [true]) B P := (htop.comp measurable_snd measurable_snd).symm
  have hVU : IdentDistrib V U P P :=
    ((heq [true] [false]).prodMk (hBL.trans hAL.symm) hWB hWA).comp
      (show Measurable (fun z : ℝ × ℝ => z.1*z.2) by fun_prop)
  have hUV : IndepFun U V P := mandelbrotCascadeSubtreeWeightedLimits_independent P W hm hi root
  have hUlaw : P.map U = cascadeAtomProductLaw (P.map (W [false])) (P.map L) := by
    unfold cascadeAtomProductLaw
    rw [← hAL.map_eq,← hWA.map_prod_eq_prod_map_map (hm _).aemeasurable hmA.aemeasurable,
      Measure.map_map (by fun_prop) ((hm _).prodMk hmA)]
    rfl
  have hAE : L =ᵐ[P] (fun ω => (U ω+V ω)/2) := by
    filter_upwards [mandelbrotCascadeLimit_fixed_point P W hm hi heq hmean hsecond root] with ω hω
    change L ω=W [false] ω/2*A ω+W [true] ω/2*B ω at hω
    change L ω=(W [false] ω*A ω+W [true] ω*B ω)/2
    linarith
  calc
    P.map L = P.map (fun ω => (U ω+V ω)/2) := Measure.map_congr hAE
    _ = ((P.map U).prod (P.map V)).map (fun z : ℝ × ℝ => (z.1+z.2)/2) := by
      rw [← hUV.map_prod_eq_prod_map_map hmU.aemeasurable hmV.aemeasurable,
        Measure.map_map (by fun_prop) (hmU.prodMk hmV)]
      rfl
    _ = _ := by rw [hVU.map_eq,hUlaw]; rfl

theorem mandelbrotCascadeLimit_no_atoms
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0<W [false] ω)
    (hnc : ¬ (W [false] =ᵐ[P] fun _ => 1)) (root : ℝ) (hroot : 0<root) :
    ∀ x : ℝ, P {ω | mandelbrotCascadeLimit W root ω=x}=0 := by
  let ν := P.map (W [false])
  let μ := P.map (mandelbrotCascadeLimit W root)
  have hmL := mandelbrotCascadeLimit_measurable W hm root
  obtain ⟨hW2,_⟩ := mandelbrotCascade_weights_L2_from_second_moment_bound P W hm heq hsecond
  have hνpos : ∀ᵐ w ∂ν, 0<w := (ae_map_iff (hm _).aemeasurable measurableSet_Ioi).mpr hpositive
  have hνI : Integrable id ν := by
    apply (integrable_map_measure aestronglyMeasurable_id (hm _).aemeasurable).mpr
    exact (hW2 [false]).integrable (by norm_num)
  have hνmean : (∫ w,w ∂ν)=1 := by
    change (∫ w,id w ∂P.map (W [false]))=1
    rw [integral_map (hm _).aemeasurable aestronglyMeasurable_id]
    exact hmean _
  have hνnc : ¬ (∀ᵐ w ∂ν,w=1) := by
    intro h
    exact hnc ((ae_map_iff (hm _).aemeasurable (measurableSet_eq_fun measurable_id measurable_const)).mp h)
  have hμmean : 0<∫ x,x ∂μ := by
    change 0<∫ x,id x ∂P.map (mandelbrotCascadeLimit W root)
    rw [integral_map hmL.aemeasurable aestronglyMeasurable_id]
    change 0<∫ ω,mandelbrotCascadeLimit W root ω ∂P
    rw [(mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.2]
    exact hroot
  have hzero := cascadeAtomLaw_no_atoms ν μ hνpos hνI hνmean hνnc hμmean
    (mandelbrotCascadeLimit_smoothing_law P W hm hi heq hmean hsecond root)
  intro x
  have hh := hzero x
  rw [Measure.map_apply hmL (measurableSet_singleton x)] at hh
  exact hh

end ProSto.Martingales
