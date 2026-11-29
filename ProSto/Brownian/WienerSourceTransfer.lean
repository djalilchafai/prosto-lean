import ProSto.Brownian.WienerSourceFiniteDimensionalUniqueness
import ProSto.Brownian.WienerSourcePathRepresentative
import ProSto.Brownian.WienerSourceMeasureExt

/-! The original Brownian process transfers to the actual continuous Wiener
path space, and every bounded cylindrical real test has its stated integral. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_continuous_path_hasLaw
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) :
    ∃ X : Ω → SourceWienerPath d, Measurable X ∧
      (∀ᵐ ω ∂P, ∀ t, X ω t=B t ω) ∧ HasLaw X (sourceWienerMeasure d) P := by
  obtain ⟨X,hmX,hX⟩ := source_continuous_path_representative P B
    (fun t => (hB.adapted t).mono (F.le t) le_rfl) hB.continuous_ae
  refine ⟨X,hmX,hX,hmX.aemeasurable,?_⟩
  haveI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  apply sourceWiener_measure_ext_positive
  intro I
  let V : SourceWienerPath d → I → Fin d → ℝ := fun w i => sourceWienerEvaluation d i.val.val w
  have hmV : Measurable V := Measurable.of_eval (fun i => sourceWienerEvaluation_measurable d _)
  rw [Measure.map_map hmV hmX]
  have he : (V ∘ X) =ᵐ[P] (fun ω (i : I) => B i.val.val ω) := by
    filter_upwards [hX] with ω hω
    exact funext (fun i => hω _)
  rw [Measure.map_congr he]
  exact (sourceBrownian_finite_positions_identDistrib P (sourceWienerMeasure d) F (sourceWienerFiltration d)
    B (sourceWienerEvaluation d) hB (sourceWiener_canonical_Brownian d) (fun i : I => i.val.val)).map_eq

theorem sourceWiener_bounded_cylindrical_transfer
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (v : ι → ℝ≥0) (φ : (ι → Fin d → ℝ) → ℝ) (hφ : Measurable φ)
    (M : ℝ) (hb : ∀ x, |φ x|≤M) :
    Integrable (fun ω => φ (fun i => B (v i) ω)) P ∧
    Integrable (fun w : SourceWienerPath d => φ (fun i => w (v i))) (sourceWienerMeasure d) ∧
    (∫ ω, φ (fun i => B (v i) ω) ∂P)=
      ∫ w, φ (fun i => w (v i)) ∂sourceWienerMeasure d := by
  have h := sourceBrownian_finite_positions_identDistrib P (sourceWienerMeasure d) F (sourceWienerFiltration d)
    B (sourceWienerEvaluation d) hB (sourceWiener_canonical_Brownian d) v
  have hmB : Measurable (fun ω => φ (fun i => B (v i) ω)) :=
    hφ.comp (Measurable.of_eval (fun i => (hB.adapted (v i)).mono (F.le (v i)) le_rfl))
  have hmW : Measurable (fun w : SourceWienerPath d => φ (fun i => w (v i))) :=
    hφ.comp (Measurable.of_eval (fun i => sourceWienerEvaluation_measurable d (v i)))
  refine ⟨Integrable.of_bound hmB.aestronglyMeasurable M (Filter.Eventually.of_forall (fun ω => ?_)),
    Integrable.of_bound hmW.aestronglyMeasurable M (Filter.Eventually.of_forall (fun w => ?_)),?_⟩
  · simpa only [Real.norm_eq_abs] using hb (fun i => B (v i) ω)
  · simpa only [Real.norm_eq_abs] using hb (fun i => w (v i))
  · exact (h.comp hφ).integral_eq

end ProSto.Brownian
