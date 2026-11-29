import ProSto.Brownian.BrownianCompletedLevelHitting

/-! Adding ambient null sets to a filtration, as explicitly stipulated by the
source whenever hitting times are used. Martingales extend by AE event
representatives; no independent-increment or optional-stop contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

@[instance_reducible] def brownianNullAugmentedField {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := @MeasurableSet Ω mΩ A ∧ ∃ E, MeasurableSet[m] E ∧ A =ᵐ[P] E
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ, ∅, @MeasurableSet.empty Ω m, Filter.EventuallyEq.rfl⟩
  measurableSet_compl A hA := by
    obtain ⟨hAm, E, hEm, hAE⟩ := hA
    refine ⟨hAm.compl, Eᶜ, hEm.compl, ?_⟩
    filter_upwards [hAE] with ω hω
    simp only [mem_compl_iff, hω]
  measurableSet_iUnion A hA := by
    choose E hE he using fun n => (hA n).2
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), ⋃ n, E n,
      MeasurableSet.iUnion hE, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    change (ω ∈ ⋃ n, A n) = (ω ∈ ⋃ n, E n)
    simp only [mem_iUnion]
    exact propext (exists_congr fun n => Eq.to_iff (hω n))

lemma brownianNullAugmentedField_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) : @brownianNullAugmentedField Ω mΩ P m ≤ mΩ :=
  fun _ hA => hA.1

lemma brownianNullAugmentedField_base_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    m ≤ @brownianNullAugmentedField Ω mΩ P m :=
  fun A hA => ⟨hm A hA, A, hA, Filter.EventuallyEq.rfl⟩

def brownianNullAugmentedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq t := @brownianNullAugmentedField Ω mΩ P (F t)
  mono' := by
    intro s t hst A hA
    obtain ⟨hAm, E, hEm, hAE⟩ := hA
    exact ⟨hAm, E, F.mono hst E hEm, hAE⟩
  le' t := @brownianNullAugmentedField_le Ω mΩ P (F t)

lemma brownianNullAugmentedFiltration_base_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    F t ≤ brownianNullAugmentedFiltration P F t :=
  @brownianNullAugmentedField_base_le Ω mΩ P (F t) (F.le t)

/-- The printed complete-filtration convention already entails completeness
of the ambient measure, so using that ambient instance adds no premise. -/
lemma BrownianCompleteFiltration.ambient_isComplete {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (h : BrownianCompleteFiltration P F) : P.IsComplete := by
  apply Measure.isComplete_iff.mpr
  intro A hA
  exact F.le 0 A (h A hA)

/-- On the source's complete ambient probability space, the constructed
filtration satisfies precisely its printed F₀ convention. -/
theorem brownianNullAugmentedFiltration_complete {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete]
    (F : Filtration ℝ≥0 mΩ) : BrownianCompleteFiltration P (brownianNullAugmentedFiltration P F) := by
  intro A hA
  refine ⟨@measurableSet_of_null Ω mΩ P A inferInstance hA, ∅, @MeasurableSet.empty Ω (F 0), ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ A := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hA
  filter_upwards [hae] with ω hω
  simp only [mem_empty_iff_false, hω]

/-- A martingale remains a martingale after this null-set augmentation. -/
theorem brownianNullAugmentedFiltration_martingale {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P) :
    Martingale M (brownianNullAugmentedFiltration P F) P := by
  have hadapt : ∀ t, StronglyMeasurable[brownianNullAugmentedFiltration P F t] (M t) :=
    fun t => (hM.stronglyAdapted t).mono (brownianNullAugmentedFiltration_base_le P F t)
  refine ⟨hadapt, ?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((brownianNullAugmentedFiltration P F).le s)
    (hM.integrable t)
  · intro A _ _
    exact (hM.integrable s).integrableOn
  · intro A hA _
    obtain ⟨_, E, hE, hAE⟩ := hA
    rw [Measure.restrict_congr_set hAE]
    exact hM.setIntegral_eq hst hE
  · exact (hadapt s).aestronglyMeasurable
end ProSto.Brownian
