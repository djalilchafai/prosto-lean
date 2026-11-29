import ProSto.Brownian.BmpropSmallTimeSupAssembly
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Joint independence of the shifted observation vector from the past and the
germ, as used in the French proof of Blumenthal's law at lines 622–627. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- All post-shift observations, considered as one vector, are independent of
the entire natural past at the shift, hence of its positive-time germ. -/
theorem brownian_shiftedVector_indep_natural_and_germ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    {k : ℕ} (times : Fin k → ℝ≥0) (ε : ℝ≥0) (hε : 0 < ε)
    (ht : ∀ i, ε ≤ times i) :
    let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
    let mV := MeasurableSpace.comap (fun ω i => X (times i) ω - X ε ω) inferInstance
    Indep mV (F ε) P ∧ Indep mV (bmpropF0plusAll F) P := by
  let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
  let V := fun ω (i : Fin k) => X (times i) ω - X ε ω
  let eval := fun (p : ℝ≥0 → ℝ) (i : Fin k) => p (times i - ε)
  have hEval : Measurable eval := Measurable.of_eval fun _ => measurable_pi_apply _
  have hPast : Indep (MeasurableSpace.comap V inferInstance) (F ε) P := by
    change Indep (MeasurableSpace.comap V inferInstance)
      (Filtration.natural X (fun t => (hm t).stronglyMeasurable) ε) P
    rw [Filtration.natural_eq_comap]
    have h : IndepFun (eval ∘ (fun ω t => X (ε + t) ω - X ε ω))
        (id ∘ (fun ω (t : Set.Iic ε) => X t ω)) P :=
      (hX.indepFun_shift ε).comp hEval measurable_id
    have hV : eval ∘ (fun ω t => X (ε + t) ω - X ε ω) = V := by
      funext ω i
      simp only [Function.comp_apply, eval, V, add_tsub_cancel_of_le (ht i)]
    rw [hV] at h
    exact (IndepFun_iff_Indep _ _ _).mp h
  have hg : bmpropF0plusAll F ≤ F ε := iInf_le (fun t : {t : ℝ≥0 // 0 < t} => F t) ⟨ε, hε⟩
  exact ⟨hPast, indep_of_indep_of_le_right hPast hg⟩

/-- The French scalar zero-start process and the source's strictly increasing
tuple with a shift strictly between zero and its first observation. -/
theorem IsFrenchSourceBrownian.shiftedVector_indep_natural_and_germ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (k : ℕ)
    (times : Fin (k + 1) ↪o {t : ℝ≥0 // 0 < t}) (ε : ℝ≥0)
    (hε : 0 < ε) (hfirst : ε < (times 0).val) :
    let F := Filtration.natural (fun t ω => B t ω 0)
      (fun t => ((measurable_pi_apply 0).comp (hB.measurable t)).stronglyMeasurable)
    let mV := MeasurableSpace.comap (fun ω i => B (times i).val ω 0 - B ε ω 0) inferInstance
    Indep mV (F ε) P ∧ Indep mV (bmpropF0plusAll F) P := by
  have hs := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  exact brownian_shiftedVector_indep_natural_and_germ hs.toIsPreBrownianReal
    (fun t => (measurable_pi_apply 0).comp (hB.measurable t))
    (fun i => (times i).val) ε hε (fun i => hfirst.le.trans (times.monotone (Fin.zero_le i)))

end ProSto.Brownian
