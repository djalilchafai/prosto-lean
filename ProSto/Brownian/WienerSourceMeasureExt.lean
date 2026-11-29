import ProSto.Brownian.WienerSourcePositiveCylinders
import Mathlib.MeasureTheory.Constructions.Projective

/-! Uniqueness on the actual continuous path space from positive-time
finite-dimensional laws. No measurability of the image in an uncountable
product path space is assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceWiener_measure_ext_positive {d : ℕ}
    (P Q : Measure (SourceWienerPath d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfinite : ∀ I : Finset {t : ℝ≥0 // 0<t},
      P.map (fun w (i : I) => sourceWienerEvaluation d i.val.val w)=
        Q.map (fun w (i : I) => sourceWienerEvaluation d i.val.val w)) : P=Q := by
  let R : SourceWienerPath d → {t : ℝ≥0 // 0<t} → Fin d → ℝ :=
    fun w t => sourceWienerEvaluation d t.val w
  have hR : Measurable R := Measurable.of_eval (fun t => sourceWienerEvaluation_measurable d t.val)
  have hmap : P.map R=Q.map R := by
    apply IsProjectiveLimit.unique (P := fun I => (P.map R).map I.restrict) (fun _ => rfl)
    intro I
    have hm : Measurable (I.restrict : ({t : ℝ≥0 // 0<t} → Fin d → ℝ) → I → Fin d → ℝ) :=
      Measurable.of_eval (fun i => measurable_pi_apply i.val)
    change (Q.map R).map I.restrict=(P.map R).map I.restrict
    rw [Measure.map_map hm hR,Measure.map_map hm hR]
    exact (hfinite I).symm
  have hspace : (inferInstance : MeasurableSpace (SourceWienerPath d))=MeasurableSpace.comap R inferInstance := by
    rw [sourceWiener_positive_cylindrical_sigma]
    exact (MeasurableSpace.comap_process_pi (fun (t : {t : ℝ≥0 // 0<t}) w => sourceWienerEvaluation d t.val w)).symm
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap R inferInstance] A := hspace ▸ hA
  obtain ⟨S,hS,hSA⟩ := hA'
  have h := congrArg (fun ν : Measure ({t : ℝ≥0 // 0<t} → Fin d → ℝ) => ν S) hmap
  rw [Measure.map_apply hR hS,Measure.map_apply hR hS,hSA] at h
  exact h

end ProSto.Brownian
