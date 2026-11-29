import ProSto.Basics.StableLevyCountableIndependentSelection

/-! Integrable count-dependent bounds for independent selection. The
countable family of almost-sure bounds gives one common almost-sure event;
no bounded original-law contract, filtration completeness, or assumed
conditional expectation identity is used. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_selection_condExp_integrable_bound {Ω A J E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Ω → J) (hC : Measurable C)
    (X : Ω → A) (hX : Measurable X) (hCX : IndepFun C X P)
    (G : J → A → E) (hG : ∀ j, Measurable (G j)) (K : J → ℝ)
    (hK : ∀ j, ∀ᵐ ω ∂P, ‖G j (X ω)‖ ≤ K j) (hKC : Integrable (fun ω => K (C ω)) P) :
    P[(fun ω => G (C ω) (X ω)) | MeasurableSpace.comap C inferInstance] =ᵐ[P]
      (fun ω => ∫ a, G (C ω) a ∂P.map X) := by
  let f : Ω → E := fun ω => G (C ω) (X ω)
  let g : J → Ω → E := fun j ω => G j (X ω)
  have hm : MeasurableSpace.comap C inferInstance ≤ ‹MeasurableSpace Ω› := hC.comap_le
  have hJoint : Measurable (fun p : J × A => G p.1 p.2) := measurable_from_prod_countable_right hG
  have hfmeas : Measurable f := hJoint.comp (hC.prodMk hX)
  have hf : Integrable f P := hKC.mono' hfmeas.aestronglyMeasurable
    ((ae_all_iff.mpr hK).mono (fun ω hω => hω (C ω)))
  have hgmeas (j : J) : Measurable (g j) := (hG j).comp hX
  have hg (j : J) : Integrable (g j) P :=
    (integrable_const (K j)).mono' (hgmeas j).aestronglyMeasurable (hK j)
  have hfixed (j : J) : P[g j | MeasurableSpace.comap C inferInstance] =ᵐ[P]
      (fun _ => ∫ a, G j a ∂P.map X) := by
    have hind : IndepFun (g j) C P := hCX.symm.comp (hG j) measurable_id
    have hh := condExp_indep_eq (hgmeas j).comap_le hm
      (show StronglyMeasurable[MeasurableSpace.comap (g j) inferInstance] (g j) from
        (comap_measurable (g j)).stronglyMeasurable) hind
    have he := integral_map (μ := P) hX.aemeasurable (hG j).aestronglyMeasurable
    exact hh.trans (Eventually.of_forall (fun _ => he.symm))
  have hlocal (j : J) : ∀ᵐ ω ∂P, C ω = j →
      P[f | MeasurableSpace.comap C inferInstance] ω = ∫ a, G j a ∂P.map X := by
    let s : Set Ω := {ω | C ω = j}
    have hs : MeasurableSet[MeasurableSpace.comap C inferInstance] s := ⟨{j},measurableSet_singleton j,rfl⟩
    have he : s.indicator f = s.indicator (g j) := by
      funext ω
      by_cases hn : ω ∈ s
      · rw [Set.indicator_of_mem hn,Set.indicator_of_mem hn]
        dsimp only [f,g]
        rw [show C ω = j from hn]
      · rw [Set.indicator_of_notMem hn,Set.indicator_of_notMem hn]
    have hh := (condExp_indicator hf hs).symm.trans
      ((condExp_congr_ae (Eventually.of_forall (congrFun he))).trans (condExp_indicator (hg j) hs))
    filter_upwards [hh,hfixed j] with ω hω hjω hn
    have hsω : ω ∈ s := hn
    rw [Set.indicator_of_mem hsω,Set.indicator_of_mem hsω] at hω
    exact hω.trans hjω
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  exact hω (C ω) rfl

end ProSto.Basics
