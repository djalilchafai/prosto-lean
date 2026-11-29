import ProSto.Brownian.WienerSourcePathSpace
import ProSto.Brownian.BmFourierLaplaceFiniteIncrementEquivalence

/-! The coordinate process under the actual constructed Wiener measure is
Brownian for its actual natural filtration. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_finite_increment_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) {n : ℕ}
    (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    HasLaw (fun ω (i : Fin n) => B (u i.succ) ω-B (u i.castSucc) ω)
      (Measure.pi (fun i : Fin n => sourceBrownianGaussian d (u i.succ-u i.castSucc))) P := by
  have h := filtered_stationary_increment_finite_law P F B hB.adapted (sourceBrownianGaussian d)
    hB.increment_indep_le hB.increment_law_le 0 Set.univ MeasurableSet.univ (by simp) u hu
  simpa only [zero_add, ProbabilityTheory.cond_univ] using h

def sourceWienerFiltration (d : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (SourceWienerPath d)) :=
  Filtration.natural (sourceWienerEvaluation d) (fun t => (sourceWienerEvaluation_measurable d t).stronglyMeasurable)

theorem sourceWiener_finite_increment_law (d : ℕ) {n : ℕ}
    (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    HasLaw (fun w (i : Fin n) => sourceWienerEvaluation d (u i.succ) w-sourceWienerEvaluation d (u i.castSucc) w)
      (Measure.pi (fun i : Fin n => sourceBrownianGaussian d (u i.succ-u i.castSucc))) (sourceWienerMeasure d) := by
  have hm : Measurable (fun w : SourceWienerPath d => fun i : Fin n =>
      sourceWienerEvaluation d (u i.succ) w-sourceWienerEvaluation d (u i.castSucc) w) :=
    Measurable.of_eval (fun i => (sourceWienerEvaluation_measurable d _).sub (sourceWienerEvaluation_measurable d _))
  refine ⟨hm.aemeasurable,?_⟩
  rw [sourceWienerMeasure, Measure.map_map hm (sourceWienerModelPath_measurable d)]
  exact (sourceBrownian_finite_increment_law (brownianSourceVectorProbability d) (brownianSourceVectorFiltration d)
    (brownianSourceVectorModel d) (brownian_source_vector_model d) u hu).map_eq

theorem sourceWiener_hasIndepIncrements (d : ℕ) :
    HasIndepIncrements (sourceWienerEvaluation d) (sourceWienerMeasure d) := by
  intro n u hu
  have hm (i : Fin n) : AEMeasurable (fun w => sourceWienerEvaluation d (u i.succ) w-
      sourceWienerEvaluation d (u i.castSucc) w) (sourceWienerMeasure d) :=
    ((sourceWienerEvaluation_measurable d _).sub (sourceWienerEvaluation_measurable d _)).aemeasurable
  apply (iIndepFun_iff_map_fun_eq_pi_map hm).mpr
  rw [(sourceWiener_finite_increment_law d u hu).map_eq]
  congr 1
  funext i
  have hl : HasLaw (fun w => sourceWienerEvaluation d (u i.succ) w-sourceWienerEvaluation d (u i.castSucc) w)
      (sourceBrownianGaussian d (u i.succ-u i.castSucc)) (sourceWienerMeasure d) := by
    rcases (hu (Fin.castSucc_le_succ i)).eq_or_lt with he | he
    · rw [← he]
      simp only [sub_self,tsub_self,sourceBrownianGaussian_zero]
      exact ⟨aemeasurable_const,by simp⟩
    · exact sourceWienerEvaluation_increment_law d _ _ he
  exact hl.map_eq.symm

theorem sourceWiener_canonical_Brownian (d : ℕ) :
    IsSourceFilteredBrownian d (sourceWienerMeasure d) (sourceWienerFiltration d) (sourceWienerEvaluation d) := by
  have hl (s t : ℝ≥0) (hst : s≤t) : HasLaw (fun w => sourceWienerEvaluation d t w-sourceWienerEvaluation d s w)
      (sourceBrownianGaussian d (t-s)) (sourceWienerMeasure d) := by
    rcases hst.eq_or_lt with he | he
    · subst t
      simp only [sub_self,tsub_self,sourceBrownianGaussian_zero]
      exact ⟨aemeasurable_const,by simp⟩
    · exact sourceWienerEvaluation_increment_law d s t he
  have hc : ∀ᵐ w ∂sourceWienerMeasure d, Continuous (fun t => sourceWienerEvaluation d t w) :=
    Filter.Eventually.of_forall (fun w => w.continuous)
  have h := sourceBrownian_natural_from_finite (sourceWienerEvaluation_measurable d)
    (sourceWienerEvaluation_zero_ae d) hc (sourceWiener_hasIndepIncrements d) hl
  exact ⟨h.adapted,h.continuous_ae,sourceWienerEvaluation_zero_ae d,h.increment_law,h.increment_indep⟩

end ProSto.Brownian
