import ProSto.Basics.StableLevyOriginalWalkFiniteDimensional
import ProSto.Basics.StableLevyFiniteDimensionalFamily

/-! All finite observation sets of the original walk, with no distinctness,
positivity or ordering restriction on the requested times. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_walk_arbitrary_fdd {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (u : ι → ℝ≥0) (I : Finset ι) :
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : I => stableLevyOriginalWalk X μ a n (u j.val) ω))
      atTop (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) (fun _ => P)
      (stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u I) := by
  let k := stableLevyObservationCount I u
  let v := stableLevyObservationSchedule I u
  let Q := stableLevyOrderedIncrementLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one v
  let q : (Fin (k+1) → ℝ) → (I → ℝ) := fun z j => z (stableLevyObservationPosition I u j)
  let g : EuclideanSpace ℝ (Fin (k+1)) → EuclideanSpace ℝ I := fun z => toLp 2 (q z.ofLp)
  have hg : Continuous g := (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp
    ((by fun_prop : Continuous q).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (k+1) => ℝ)))
  have hh := (stableLevy_original_walk_fdd P X hm μ hi hl h a ha v
    (stableLevyObservationSchedule_mono I u) (stableLevyObservationSchedule_zero I u)).continuous_comp hg
  have he : ∀ n, (g ∘ (fun ω => toLp 2 (fun j : Fin (k+1) => stableLevyOriginalWalk X μ a n (v j) ω))) =
      (fun ω => toLp 2 (fun j : I => stableLevyOriginalWalk X μ a n (u j.val) ω)) := by
    intro n
    funext ω
    apply congrArg (toLp 2)
    funext j
    change stableLevyOriginalWalk X μ a n (v (stableLevyObservationPosition I u j)) ω = _
    dsimp only [v]
    rw [stableLevyObservationPosition_time]
  have hh' := TendstoInDistribution.congr (h := hh)
    (fun n => Filter.Eventually.of_forall (fun ω => congrFun (he n) ω))
    (Filter.Eventually.of_forall (fun _ => rfl))
  have hnewm : AEMeasurable (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I)
      (stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u I) :=
    (by fun_prop : Measurable (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I)).aemeasurable
  have hlaw : Q.map (fun z => toLp 2 (q (stableLevyCumulativeVector z))) =
      (stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u I).map (toLp 2) := by
    rw [stableLevyFiniteObservationLaw,stableLevyOrderedValueLaw,
      Measure.map_map (by fun_prop) (stableLevyCumulativeVector_continuous k).measurable,
      Measure.map_map (by fun_prop) ((by fun_prop : Measurable q).comp (stableLevyCumulativeVector_continuous k).measurable)]
    rfl
  refine ⟨hh'.forall_aemeasurable,hnewm,?_⟩
  have heprob : (⟨Q.map (g ∘ fun z => toLp 2 (stableLevyCumulativeVector z)),inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one u I).map (toLp 2),inferInstance⟩ :=
    Subtype.ext hlaw
  rw [← heprob]
  exact hh'.tendsto

end ProSto.Basics
