import ProSto.Basics.IidRealLILFreshCoordinateProduct
import ProSto.Basics.IidRealLILFiltrationOrder

/-! Actual completed prefix filtrations and fresh interval independence at
their finite stopping times. The whole Brownian sample and finite auxiliary
history form a containing field; independence extends to its null augmentation
and then to the literal stopping field using the derived finite-stop transfer.
-/

open MeasureTheory ProbabilityTheory Set ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILAuxiliaryProduct {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) : Measure (Ω × (ℕ → A)) :=
  Q.prod (Measure.infinitePi (fun _ : ℕ => G))

instance iidRealLILAuxiliaryProduct_probability {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (Q : Measure Ω) (G : Measure A)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (iidRealLILAuxiliaryProduct Q G) := by unfold iidRealLILAuxiliaryProduct; infer_instance

@[instance_reducible] def iidRealLILPrefixTerminalField {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (n : ℕ) : MeasurableSpace (Ω × (ℕ → A)) :=
  MeasurableSpace.comap (fun z : Ω × (ℕ → A) => (z.1, iidRealLILAuxiliaryPrefix n z.2)) inferInstance

theorem iidRealLILPrefixFiltration_le_terminal {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (n : ℕ) (t : ℝ≥0) :
    iidRealLILPrefixFiltration (A := A) B hm n t ≤ iidRealLILPrefixTerminalField (Ω := Ω) (A := A) n := by
  rw [iidRealLILPrefixFiltration, iidRealLILVisibleAuxiliaryFiltration_past]
  have hp : Measurable[iidRealLILPrefixTerminalField (Ω := Ω) (A := A) n]
      (fun z : Ω × (ℕ → A) => (z.1, iidRealLILAuxiliaryPrefix n z.2)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hf : Measurable (fun p : Ω × (Fin n → A) => ((fun u : Iic t => B u p.1), p.2)) :=
    (Measurable.of_eval fun u : Iic t => (hm u).comp measurable_fst).prodMk measurable_snd
  exact measurable_iff_comap_le.mp (hf.comp hp)

def iidRealLILPrefixCompletedFiltration {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G))) :=
  brownianNullAugmentedFiltration (iidRealLILAuxiliaryProduct Q G).completion
    (iidRealLILCompleteFiltration (iidRealLILAuxiliaryProduct Q G) (iidRealLILPrefixFiltration B hm n))

theorem iidRealLILPrefixCompletedFiltration_mono {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (Q : Measure Ω) (G : Measure A)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) {n m : ℕ} (hnm : n ≤ m) (t : ℝ≥0) :
    iidRealLILPrefixCompletedFiltration Q G B hm n t ≤ iidRealLILPrefixCompletedFiltration Q G B hm m t :=
  iidRealLIL_augmented_filtration_mono _ _ _
    (iidRealLIL_completed_filtration_mono _ _ _ (iidRealLILPrefixFiltration_mono B hm hnm)) t

theorem iidRealLIL_fresh_coordinate_independent_stopping_prefix {Ω A : Type*}
    [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    (Q : Measure Ω) (G : Measure A) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (n : ℕ)
    (T : NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G) → ℝ≥0∞)
    (hT : IsStoppingTime (iidRealLILPrefixCompletedFiltration Q G B hm n) T)
    (hf : ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, T z < ∞) :
    Indep (MeasurableSpace.comap (fun z : Ω × (ℕ → A) => z.2 n) inferInstance)
      (@sourcePoissonStoppingSigma
        (NullMeasurableSpace (Ω × (ℕ → A)) (iidRealLILAuxiliaryProduct Q G)) inferInstance
        (iidRealLILPrefixCompletedFiltration Q G B hm n) T hT)
      (iidRealLILAuxiliaryProduct Q G).completion := by
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hraw := iidRealLIL_fresh_coordinate_independent_product_prefix Q G n
  have hfull := iidRealLIL_indepFun_completion P
    (fun z : Ω × (ℕ → A) => z.2 n)
    (fun z : Ω × (ℕ → A) => (z.1, iidRealLILAuxiliaryPrefix n z.2))
    ((measurable_pi_apply n).comp measurable_snd)
    (measurable_fst.prodMk ((iidRealLILAuxiliaryPrefix_measurable n).comp measurable_snd)) hraw
  have hi := (IndepFun_iff_Indep _ _ _).mp hfull
  have haug := brownianNullAugmentedField_indep_right P.completion _ _ hi
  apply iidRealLIL_indep_stoppingSigma_of_terminal P.completion
    (iidRealLILPrefixCompletedFiltration Q G B hm n) _ _ haug _ T hT hf
  intro t
  exact iidRealLIL_augmented_field_mono P.completion _ _
    (iidRealLILPrefixFiltration_le_terminal B hm n t)

end ProSto.Basics
