import ProSto.Basics.IidRealLILArrayStepReconstruction

/-! Actual joint spatial/clock step law and independence from the preceding
embedding past. The law is the explicit exit-map pushforward of the scalar
Wiener/interval product, and all restricted maps are proved for the original
recursive times of the constructed auxiliary model.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILStepLaw (G : Measure (ℝ≥0 × ℝ≥0)) : Measure (ℝ × ℝ) :=
  (iidRealLILScalarWienerMeasure.prod G).map iidRealLILPathExitStep

instance iidRealLILStepLaw_probability (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (iidRealLILStepLaw G) :=
  (Measure.isProbabilityMeasure_map_iff iidRealLILPathExitStep_measurable.aemeasurable).mpr inferInstance

theorem iidRealLIL_array_step_restricted_law {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    Measurable (iidRealLILArrayStep Q G B n) ∧
      ∀ E, MeasurableSet[iidRealLILArrayPastSigma Q G B hB hm n] E →
        ((iidRealLILAuxiliaryProduct Q G).completion.restrict E).map (iidRealLILArrayStep Q G B n) =
          (iidRealLILAuxiliaryProduct Q G).completion E • iidRealLILStepLaw G := by
  let P := iidRealLILAuxiliaryProduct Q G
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  letI := brownian_completion_isProbability P
  obtain ⟨Y, hY, heY, hpair⟩ := iidRealLIL_array_fresh_path_pair Q G B hB hm n
  have hmZraw : Measurable (fun z : Ω × (ℕ → ℝ≥0 × ℝ≥0) => z.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have hmZ : Measurable (fun z : S => z.2 n) := fun A hA => (hmZraw hA).nullMeasurableSet
  have hmPair : Measurable (fun z : S => (Y z, z.2 n)) := hY.prodMk hmZ
  have hrec := iidRealLIL_array_step_reconstruction Q G B hB hm n Y heY
  have hmStep : Measurable (iidRealLILArrayStep Q G B n) :=
    ((iidRealLILPathExitStep_measurable.comp hmPair).aemeasurable.congr hrec.symm).nullMeasurable.measurable_of_complete
  refine ⟨hmStep, ?_⟩
  intro E hE
  calc
    (P.completion.restrict E).map (iidRealLILArrayStep Q G B n) =
        (P.completion.restrict E).map (fun z => iidRealLILPathExitStep (Y z, z.2 n)) :=
      Measure.map_congr (ae_restrict_of_ae hrec)
    _ = ((P.completion.restrict E).map (fun z => (Y z, z.2 n))).map iidRealLILPathExitStep := by
      rw [Measure.map_map iidRealLILPathExitStep_measurable hmPair]
      rfl
    _ = (P.completion E • iidRealLILScalarWienerMeasure.prod G).map iidRealLILPathExitStep := by
      rw [hpair E hE]
    _ = P.completion E • iidRealLILStepLaw G := by
      rw [Measure.map_smul _ iidRealLILPathExitStep_measurable.aemeasurable]
      rfl

theorem iidRealLIL_array_step_law_independent_past {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    HasLaw (iidRealLILArrayStep Q G B n) (iidRealLILStepLaw G) (iidRealLILAuxiliaryProduct Q G).completion ∧
      Indep (MeasurableSpace.comap (iidRealLILArrayStep Q G B n) inferInstance)
        (iidRealLILArrayPastSigma Q G B hB hm n) (iidRealLILAuxiliaryProduct Q G).completion := by
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hh := iidRealLIL_array_step_restricted_law Q G B hB hm n
  have hmPast : iidRealLILArrayPastSigma Q G B hB hm n ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P)) :=
    sourcePoissonStoppingSigma_le _ _ _
  have hi := brownian_conditional_independence_of_restricted_maps
    (iidRealLILArrayPastSigma Q G B hB hm n) P.completion hmPast univ MeasurableSet.univ
    (iidRealLILArrayStep Q G B n) hh.1.aemeasurable (iidRealLILStepLaw G)
    (fun E hE => by simpa only [inter_univ] using hh.2 E hE) (by simp)
  simpa only [ProbabilityTheory.cond_univ] using hi

end ProSto.Basics
