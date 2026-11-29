import ProSto.Basics.IidRealLILPrefixTerminal

/-! Brownian motion and actual coordinate measurability in each completed
finite-prefix filtration of the constructed product model.
-/

open MeasureTheory ProbabilityTheory Set ProSto.Brownian
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLILPrefixCompleted_filtered_Brownian {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    @IsSourceFilteredBrownian
      (NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G)) inferInstance
      1 (iidRealLILAuxiliaryProduct Q G).completion (iidRealLILPrefixCompletedFiltration Q G B hm n)
      (fun t z (_ : Fin 1) => B t z.1) := by
  exact iidRealLIL_completed_augmented_filtered_Brownian
    (iidRealLILAuxiliaryProduct Q G) (iidRealLILPrefixFiltration B hm n)
    (fun t z (_ : Fin 1) => B t z.1)
    (iidRealLILVisibleAuxiliary_filtered_Brownian Q (Measure.infinitePi (fun _ : ℕ => G))
      B hB hm (iidRealLILAuxiliaryPrefix n) (iidRealLILAuxiliaryPrefix_measurable n))

theorem iidRealLILPrefixCompleted_coordinate {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (n : ℕ) (i : Fin n) (t : ℝ≥0) :
    Measurable[iidRealLILPrefixCompletedFiltration Q G B hm n t]
      (fun z : NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G) => z.2 i) := by
  have hh := iidRealLILPrefixFiltration_coordinate (A := A) B hm n i t
  have hhc : @Measurable
      (NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G)) A
      (iidRealLILCompleteFiltration (iidRealLILAuxiliaryProduct Q G)
        (iidRealLILPrefixFiltration B hm n) t) inferInstance (fun z => z.2 i) := hh
  exact hhc.mono (brownianNullAugmentedFiltration_base_le _ _ t) le_rfl

theorem iidRealLILPrefixCompleted_complete {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    BrownianCompleteFiltration (iidRealLILAuxiliaryProduct Q G).completion
      (iidRealLILPrefixCompletedFiltration Q G B hm n) :=
  brownianNullAugmentedFiltration_complete _ _

theorem iidRealLILPrefixCompleted_isBrownian {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) :
    @IsBrownianReal
      (NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G)) inferInstance
      (fun t z => B t z.1) (iidRealLILAuxiliaryProduct Q G).completion :=
  @brownian_completion_isBrownian (Ω × (ℕ → A)) inferInstance
    (iidRealLILAuxiliaryProduct Q G) (fun t z => B t z.1)
      (iidRealLIL_product_isBrownian Q (Measure.infinitePi (fun _ : ℕ => G)) B hB)

end ProSto.Basics
