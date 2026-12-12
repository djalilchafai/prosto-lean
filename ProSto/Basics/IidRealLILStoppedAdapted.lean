import ProSto.Brownian.SourceBrownianStoppedValueAEMeasurable
import ProSto.Brownian.BrownianCompletedPathSupremum

/-! Raw adaptation of actual stopped values on the complete auxiliary
filtration. The AE continuous representative is used only to prove the AE
stopping-field statement; null events in F₀ then recover the actual value.
No equality of raw filtrations under modification is asserted.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_stoppingSigma_le_of_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (t : ℝ≥0) (hb : ∀ ω, T ω ≤ t) : sourcePoissonStoppingSigma F T hT ≤ F t := by
  intro A hA
  have hh := hA.2 t
  have he : A ∩ {ω | T ω ≤ (t : ℝ≥0∞)} = A := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, hb ω, and_true]
  rwa [he] at hh

theorem iidRealLIL_bounded_stopped_value_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (t : ℝ≥0) (hb : ∀ ω, T ω ≤ t) :
    Measurable[F t] (fun ω => B (T ω).toNNReal ω) := by
  have hh := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hm hc T hT
  have hle := iidRealLIL_stoppingSigma_le_of_bounded F T hT t hb
  have hg : Measurable[F t] (hh.mk (sourceBrownianStoppedValue B T)) :=
    hh.measurable_mk.mono hle le_rfl
  intro A hA
  apply brownian_completed_event_of_ae P F hF t (hg hA)
  filter_upwards [hh.ae_eq_mk] with ω hω
  have hf : T ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hb ω)
  change (B (T ω).toNNReal ω ∈ A) ↔ (hh.mk (sourceBrownianStoppedValue B T) ω ∈ A)
  refine Iff.of_eq ?_
  simpa only [sourceBrownianStoppedValue, sourceBrownianStoppedFuture,
    ite_eq_right hf, add_zero] using congrArg (fun x : ℝ => x ∈ A) hω

def iidRealLILStoppedAt {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (t : ℝ≥0) (ω : Ω) : ℝ := B (min (T ω) (t : ℝ≥0∞)).toNNReal ω

theorem iidRealLILStoppedAt_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (t : ℝ≥0) :
    Measurable[F t] (iidRealLILStoppedAt B T t) :=
  iidRealLIL_bounded_stopped_value_measurable P F hF B hm hc _
    (hT.min (isStoppingTime_const F t)) t (fun _ => min_le_right _ _)

theorem iidRealLILStoppedAt_continuous {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) : Continuous (fun t => iidRealLILStoppedAt B T t ω) := by
  by_cases hf : T ω = ∞
  · simpa only [iidRealLILStoppedAt, hf, min_top_left, ENNReal.toNNReal_coe] using hc
  · have he : (fun t => iidRealLILStoppedAt B T t ω) =
        fun t => B (min (T ω).toNNReal t) ω := by
      funext t
      unfold iidRealLILStoppedAt
      rw [← ENNReal.coe_toNNReal hf, ← ENNReal.coe_min, ENNReal.toNNReal_coe,
        ENNReal.toNNReal_coe]
    rw [he]
    exact hc.comp (continuous_const.min continuous_id)

end ProSto.Basics
