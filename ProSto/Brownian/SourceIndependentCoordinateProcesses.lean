import ProSto.Brownian.VectorTimeInversionSourceCovariance
import ProSto.Brownian.WienerSourceTransfer
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.EnglishBrownianInitialSourceResolution
import Mathlib.Probability.IdentDistribIndep

/-! Zero-start finite-dimensional Brownian motion is equivalent to independent
scalar Brownian coordinate processes, with independence of the entire paths. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem coordinate_raw_scalar_path_law (Y : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (Y t))
    (hB : IsBrownianReal Y P) :
    IdentDistrib (fun ω t => Y t ω) (fun ω t => brownianSourceScalarModel t ω) P preBrownianNormalProduct := by
  have hX : Measurable (fun ω t => Y t ω) := Measurable.of_eval hm
  have hY : Measurable (fun ω t => brownianSourceScalarModel t ω) := Measurable.of_eval brownianSourceScalarModel_measurable
  refine ⟨hX.aemeasurable,hY.aemeasurable,?_⟩
  apply IsProjectiveLimit.unique (P := fun I => (P.map (fun ω t => Y t ω)).map I.restrict) (fun _ => rfl)
  intro I
  have hI : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) := Measurable.of_eval fun i => measurable_pi_apply _
  change (preBrownianNormalProduct.map (fun ω t => brownianSourceScalarModel t ω)).map I.restrict = (P.map (fun ω t => Y t ω)).map I.restrict
  rw [Measure.map_map hI hX,Measure.map_map hI hY]
  exact (brownianSourceScalarModel_isBrownian.hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm

theorem english_brownian_iff_independent_coordinate_processes (hm : ∀ t,Measurable (B t)) :
    (IsEnglishSourceBrownian d P B ∧ ∀ᵐ ω ∂P, B 0 ω=0) ↔
    (∀ i, IsBrownianReal (fun t ω => B t ω i) P) ∧ iIndepFun (fun (i : Fin d) ω t => B t ω i) P := by
  let X := fun (i : Fin d) ω t => B t ω i
  let Y := fun (i : Fin d) (ω : BrownianSourceVectorSample d) t => brownianSourceVectorModel d t ω i
  let Q := brownianSourceVectorProbability d
  have hsm : Measurable (fun ω t => brownianSourceScalarModel t ω) := Measurable.of_eval brownianSourceScalarModel_measurable
  have hYi : iIndepFun Y Q := iIndepFun_pi fun _ => hsm.aemeasurable
  have hY := englishBrownian_actual_vector_model d
  have hmX (i : Fin d) (t : ℝ≥0) : Measurable (fun ω => B t ω i) := (measurable_pi_apply i).comp (hm t)
  have scalarIdent (i : Fin d) (hi : IsBrownianReal (fun t ω => B t ω i) P) : IdentDistrib (X i) (Y i) P Q := by
    have he := coordinate_raw_scalar_path_law _ (hmX i) hi
    have hR := ((measurePreserving_eval (fun _ : Fin d => preBrownianNormalProduct) i).hasLaw.identDistrib
      (show HasLaw id preBrownianNormalProduct preBrownianNormalProduct from ⟨aemeasurable_id,Measure.map_id⟩)).comp hsm
    exact he.trans hR.symm
  constructor
  · rintro ⟨hb,h0⟩
    have hscalar := hb.zeroStart_coordinate_isBrownianReal h0
    refine ⟨hscalar,?_⟩
    obtain ⟨W,hmW,he,hW⟩ := sourceBrownian_continuous_path_hasLaw P _ B (hb.natural_filtered_of_zero h0)
    let f := fun (w : SourceWienerPath d) (i : Fin d) (t : ℝ≥0) => w t i
    have hf : Measurable f := Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
    have hpaths := (hW.identDistrib (sourceWienerModelPath_hasLaw d)).comp hf
    have hraw : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q :=
      (IdentDistrib.of_ae_eq hpaths.aemeasurable_fst (he.mono fun ω h => by funext i t; exact congrFun (h t) i)).symm.trans hpaths
    let ν (i : Fin d) := Q.map (Y i)
    have hLY (i : Fin d) : HasLaw (Y i) (ν i) Q := ⟨hsm.aemeasurable.comp_measurable (measurable_pi_apply i),rfl⟩
    have hLX (i : Fin d) : HasLaw (X i) (ν i) P := ⟨(scalarIdent i (hscalar i)).aemeasurable_fst,(scalarIdent i (hscalar i)).map_eq⟩
    apply (iIndepFun_iff_hasLaw_pi_pi hLX).mpr
    exact ⟨hraw.aemeasurable_fst,hraw.map_eq.trans (hYi.hasLaw_pi hLY).map_eq⟩
  · rintro ⟨hscalar,hi⟩
    have hraw := IdentDistrib.pi (fun i => scalarIdent i (hscalar i)) hi hYi
    have hc : ∀ᵐ ω ∂P,Continuous (fun t => B t ω) :=
      (ae_all_iff.mpr (fun i => (hscalar i).cont)).mono fun ω hh => continuous_pi hh
    have hz : ∀ᵐ ω ∂P,B 0 ω=0 :=
      (ae_all_iff.mpr (fun i => (hscalar i).eval_zero_ae_eq_zero)).mono fun ω hh => funext hh
    have eval (k : Fin d) (r : ℝ≥0) : Measurable (fun w : Fin d → ℝ≥0 → ℝ => w k r) :=
      (measurable_pi_apply r).comp (measurable_pi_apply k)
    have hinc (s t : ℝ≥0) (hst : s≤t) : HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P := by
      let f := fun (w : Fin d → ℝ≥0 → ℝ) (i : Fin d) => w i t-w i s
      have hf : Measurable f := Measurable.of_eval fun i =>
        (eval i t).sub (eval i s)
      have he := hraw.comp hf
      exact ⟨he.aemeasurable_fst,he.map_eq.trans (hY.increment_law s t hst).map_eq⟩
    refine ⟨⟨hm,hc,?_,hinc⟩,hz⟩
    intro n u hu hs
    let f := fun (w : Fin d → ℝ≥0 → ℝ) (k : Fin n) (i : Fin d) => w i (u k.succ)-w i (u k.castSucc)
    have hf : Measurable f := Measurable.of_eval fun k => Measurable.of_eval fun i =>
      (eval i (u k.succ)).sub (eval i (u k.castSucc))
    have he := hraw.comp hf
    have hn (k : Fin n) := hs.monotone (Fin.castSucc_le_succ k)
    apply (iIndepFun_iff_hasLaw_pi_pi (fun k => hinc _ _ (hn k))).mpr
    exact ⟨he.aemeasurable_fst,he.map_eq.trans ((hY.independent n u hu hs).hasLaw_pi
      (fun k => hY.increment_law _ _ (hn k))).map_eq⟩

theorem french_brownian_iff_independent_coordinate_processes (hm : ∀ t,Measurable (B t)) :
    (IsFrenchSourceBrownian d P B ∧ ∀ᵐ ω ∂P, B 0 ω=0) ↔
    (∀ i, IsBrownianReal (fun t ω => B t ω i) P) ∧ iIndepFun (fun (i : Fin d) ω t => B t ω i) P := by
  rw [← english_brownian_iff_independent_coordinate_processes hm]
  exact ⟨fun ⟨h,hz⟩ => ⟨h.toIsEnglishSourceBrownian,hz⟩,
    fun ⟨h,hz⟩ => ⟨h.isFrench_of_deterministic_initial 0 hz,hz⟩⟩

end ProSto.Brownian
