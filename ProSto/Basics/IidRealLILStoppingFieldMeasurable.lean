import ProSto.Basics.IidRealLILFiltrationOrder
import ProSto.Brownian.SourceBrownianStoppedValueAEMeasurable

/-! Actual stopped values in the complete auxiliary stopping field. AE
representatives are upgraded using the actual null-set convention in F₀;
the original final iid space will not receive a completeness assumption.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_measurable_of_ae_eq {Ω V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hc : ∀ N : Set Ω, P N = 0 → MeasurableSet[m] N)
    (f g : Ω → V) (hg : Measurable[m] g) (he : f =ᵐ[P] g) : Measurable[m] f := by
  letI : MeasurableSpace Ω := mΩ
  let F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 m hm
  have hF : BrownianCompleteFiltration P F := hc
  intro A hA
  apply brownian_completed_event_of_ae P F hF 0 (hg hA)
  filter_upwards [he] with ω hω
  simp only [mem_preimage, hω]

theorem iidRealLIL_stopped_value_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hf : ∀ᵐ ω ∂P, T ω < ∞) :
    Measurable[@sourcePoissonStoppingSigma Ω mΩ F T hT] (fun ω => B (T ω).toNNReal ω) := by
  let m := @sourcePoissonStoppingSigma Ω mΩ F T hT
  letI : MeasurableSpace Ω := mΩ
  have hle : m ≤ mΩ := sourcePoissonStoppingSigma_le F T hT
  have hnull (N : Set Ω) (hN : P N = 0) : MeasurableSet[m] N :=
    iidRealLIL_initial_le_stoppingSigma F T hT N (hF N hN)
  have hh := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hm hc T hT
  have hraw : Measurable[m] (sourceBrownianStoppedValue B T) :=
    iidRealLIL_measurable_of_ae_eq P m hle hnull _ _ hh.measurable_mk hh.ae_eq_mk
  apply iidRealLIL_measurable_of_ae_eq P m hle hnull _ _ hraw
  filter_upwards [hf] with ω hω
  simp only [sourceBrownianStoppedValue, sourceBrownianStoppedFuture,
    ite_eq_right hω.ne, add_zero]

theorem iidRealLIL_stoppingSigma_mono_time {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (T U : Ω → ℝ≥0∞)
    (hT : IsStoppingTime F T) (hU : IsStoppingTime F U) (hle : ∀ ω, T ω ≤ U ω) :
    @sourcePoissonStoppingSigma Ω mΩ F T hT ≤ @sourcePoissonStoppingSigma Ω mΩ F U hU := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  have he : A ∩ {ω | U ω ≤ (t : ℝ≥0∞)} =
      (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}) ∩ {ω | U ω ≤ (t : ℝ≥0∞)} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨ha, hu⟩
      exact ⟨⟨ha, (hle ω).trans hu⟩, hu⟩
    · rintro ⟨⟨ha, _⟩, hu⟩
      exact ⟨ha, hu⟩
  rw [he]
  exact (hA.2 t).inter (hU t)

end ProSto.Basics
