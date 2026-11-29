import ProSto.Basics.IidRealLILBrownianPathLaw
import ProSto.Brownian.BrownianFiniteStoppedPathSymmetry

/-! The actual scalar future at an AE finite stopping time, for the supplied
filtered Brownian process. Strong Markov supplies its full path law and past
independence; the Brownian finite laws are then derived from that identity.
The auxiliary complete space makes the actual future raw measurable.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_stopped_Brownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hFB : IsSourceFilteredBrownian 1 P F (fun t ω (_ : Fin 1) => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hf : ∀ᵐ ω ∂P, T ω < ∞) :
    Measurable (scalarBrownianStoppedShift B T) ∧
      IsBrownianReal (fun t ω => scalarBrownianStoppedShift B T ω t) P ∧
      P.map (scalarBrownianStoppedShift B T) = P.map (fun ω t => B t ω) ∧
      Indep (MeasurableSpace.comap (scalarBrownianStoppedShift B T) inferInstance)
        (sourcePoissonStoppingSigma F T hT) P := by
  let V : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ => B t ω
  let S := sourceBrownianStoppedShift V T
  let Y := scalarBrownianStoppedShift B T
  let e : (ℝ≥0 → Fin 1 → ℝ) → ℝ≥0 → ℝ := fun p t => p t 0
  have he : Measurable e := Measurable.of_eval fun t =>
    (measurable_pi_apply 0).comp (measurable_pi_apply t)
  have hmV : Measurable (fun ω t => V t ω) :=
    Measurable.of_eval fun t => Measurable.of_eval fun _ => hm t
  have hE : {ω | T ω < ∞} =ᵐ[P] univ := by
    filter_upwards [hf] with ω hω
    simp only [mem_univ, eq_true, hω]
  have hp : P {ω | T ω < ∞} = 1 := by rw [measure_congr hE, measure_univ]
  have hcond : cond P {ω | T ω < ∞} = P := by
    simp only [ProbabilityTheory.cond, hp, inv_one, one_smul,
      Measure.restrict_congr_set hE, Measure.restrict_univ]
  have hh := bm_strong_markov_ae_companion 1 P F V hFB T hT
    (by rw [hp]; exact zero_lt_one)
  rw [hcond] at hh
  have hmS : AEMeasurable S P := hh.2.2.2.1.aemeasurable
  have hmY : AEMeasurable Y P := he.comp_aemeasurable hmS
  have hYlaw : P.map Y = P.map (fun ω t => B t ω) := by
    have hl := congrArg (fun μ => μ.map e) hh.2.2.2.1.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hmS,
      Measure.map_map he hmV] at hl
    exact hl
  have hcY : ∀ᵐ ω ∂P, Continuous (Y ω) := by
    filter_upwards [hh.2.2.2.2.2.2.1] with ω hω
    exact (continuous_apply 0).comp hω
  refine ⟨hmY.nullMeasurable.measurable_of_complete,
    iidRealLIL_isBrownian_of_path_law P P B Y hB hm hmY hcY hYlaw, hYlaw, ?_⟩
  apply indep_of_indep_of_le_left hh.2.2.2.2.1
  change MeasurableSpace.comap (e ∘ S) inferInstance ≤ MeasurableSpace.comap S inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono he.comap_le

end ProSto.Basics
