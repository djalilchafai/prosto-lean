import ProSto.Brownian.SourceWienerDeterministicClock
import ProSto.Brownian.SourceWienerGaussianGramLaw
import ProSto.Brownian.DonskerPathMeasureExt

/-! Whole continuous-path law for the deterministic energy time change,
including finite and flat clocks. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_clock_path_law (f : SourceWienerHilbert) :
    let A := sourceWienerEnergyClock f
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M (sourceWienerIntegralFiltration B hm) P ∧
      (∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      ∃ U V : Ω → C(ℝ≥0,ℝ), Measurable U ∧ Measurable V ∧
        (∀ᵐ ω ∂P, ∀ t, U ω t = M t ω) ∧ (∀ᵐ ω ∂P, ∀ t, V ω t = B (A t) ω) ∧
        IdentDistrib U V P P := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let A := sourceWienerEnergyClock f
  let X := sourceWienerVariable P B hB
  obtain ⟨_,hc,hmon,_,_⟩ := source_wiener_energy_clock_properties f
  obtain ⟨M,hM,_,he,_,Z,hmZ,hcZ,hZ⟩ := source_wiener_progressive_continuous_martingale P B hB hm f
  let U : Ω → C(ℝ≥0,ℝ) := fun ω => ⟨fun t => Z t ω,hcZ ω⟩
  let V : Ω → C(ℝ≥0,ℝ) := fun ω => (sourceWienerBrownianPath P B hB hm ω).comp ⟨A,hc⟩
  have hU : Measurable U := ContinuousMap.measurable_iff_eval.mpr hmZ
  have hV : Measurable V := ContinuousMap.measurable_iff_eval.mpr (fun t =>
    (ContinuousMap.measurable_eval (A t)).comp (sourceWienerBrownianPath_measurable P B hB hm))
  have hu (t) : (fun ω => U ω t) =ᵐ[P] X (sourceWienerPast t f) :=
    (show (fun ω => U ω t) =ᵐ[P] M t from hZ.mono fun ω h => (h t).symm).trans (he t)
  have hv (t) : (fun ω => V ω t) =ᵐ[P] X (sourceWienerTimeVector (A t)) := by
    have htime : X (sourceWienerTimeVector (A t)) =ᵐ[P] B (A t) := by
      change (sourceWienerIntegral P B hB (sourceWienerTimeVector (A t)) : Ω → ℝ) =ᵐ[P] _
      rw [sourceWienerIntegral_time]
      exact sourceWienerBrownianLp_ae _ _ _ _
    exact (show (fun ω => V ω t) =ᵐ[P] B (A t) from (sourceWienerBrownianPath_ae P B hB hm).mono fun ω h => h (A t)).trans htime.symm
  refine ⟨M,hM,he,U,V,hU,hV,hZ.mono (fun _ h t => (h t).symm),
    (sourceWienerBrownianPath_ae P B hB hm).mono (fun _ h t => h (A t)),hU.aemeasurable,hV.aemeasurable,?_⟩
  let : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  apply donsker_continuous_path_measure_ext
  intro S
  let e := Fintype.equivFin S
  let times := fun i => (e.symm i).val
  let C := fun i => sourceWienerPast (times i) f
  let D := fun i => sourceWienerTimeVector (A (times i))
  have hG : (fun i j => inner ℝ (C i) (C j)) = (fun i j => inner ℝ (D i) (D j)) := by
    funext i j
    change inner ℝ (sourceWienerPast _ _) (sourceWienerPast _ _) =
      inner ℝ (sourceWienerTimeVector _) (sourceWienerTimeVector _)
    rw [source_wiener_past_gram, sourceWienerTimeVector_inner, ← NNReal.coe_min]
    exact congrArg (fun x : ℝ≥0 => (x:ℝ)) (hmon.map_min)
  have hl₁ := (source_wiener_joint_gram_law P B hB C).2.1
  have hl₂ := (source_wiener_joint_gram_law P B hB D).2.1
  rw [hG] at hl₁
  let R := fun (x : EuclideanSpace ℝ (Fin (Fintype.card S))) => WithLp.toLp 2 (fun i : S => x (e i))
  have hr : Measurable R := (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval (fun i => (PiLp.continuous_apply 2 _ (e i)).measurable))
  have hid := (hl₁.identDistrib hl₂).comp hr
  rw [Measure.map_map (donskerFiniteEvaluation_continuous S).measurable hU,
    Measure.map_map (donskerFiniteEvaluation_continuous S).measurable hV]
  calc
    _ = P.map (R ∘ fun ω => WithLp.toLp 2 (fun i => X (C i) ω)) := by
      apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr (fun i : S => hu i)] with ω hω
      ext i
      simpa [R,Function.comp_def,C,times,donskerFiniteEvaluation] using hω i
    _ = _ := hid.map_eq
    _ = _ := by
      apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr (fun i : S => hv i)] with ω hω
      ext i
      simpa [R,Function.comp_def,D,times,donskerFiniteEvaluation,X] using (hω i).symm

end ProSto.Brownian
