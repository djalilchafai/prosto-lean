import ProSto.Basics.StableLevyCompoundFinitePrefixParameters
import Mathlib.Probability.HasLaw

/-! The actual finite wait/mark prefixes have the product of their
original exponential and mark laws. No arrival-time or jump-path law is
supplied as a premise; independence is derived from the constructed input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyCompoundFinitePrefixInput (μ : Measure ℝ) (rate : ℝ) (k : ℕ) :
    Measure ((Fin k → ℝ) × (Fin k → ℝ)) :=
  (Measure.pi (fun _ : Fin k => expMeasure rate)).prod (Measure.pi (fun _ : Fin k => μ))

def stableLevyCompoundFiniteWaitMarkPrefix (k : ℕ) (ω : StableLevyCompoundPathSample) :
    (Fin k → ℝ) × (Fin k → ℝ) := (fun i => ω.1.val i.val,fun i => ω.2 i.val)

theorem stableLevyCompoundFiniteWaitMarkPrefix_measurable (k : ℕ) :
    Measurable (stableLevyCompoundFiniteWaitMarkPrefix k) := by
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.val).comp (measurable_subtype_coe.comp measurable_fst))
  · exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.val).comp measurable_snd)

theorem stableLevyCompoundFiniteWaitMarkPrefix_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (k : ℕ) :
    HasLaw (stableLevyCompoundFiniteWaitMarkPrefix k) (stableLevyCompoundFinitePrefixInput μ rate k)
      (stableLevyCompoundPathInput μ rate) := by
  have hwait : HasLaw (fun w : SourcePoissonGoodClock => fun i : Fin k => w.val i.val)
      (Measure.pi (fun _ : Fin k => expMeasure rate)) (sourcePoissonGoodClockLaw rate) :=
    iIndepFun.hasLaw_pi (fun i => sourcePoissonGoodClockLaw_coordinate_law rate hr i.val)
      ((sourcePoissonGoodClockLaw_independent rate hr).precomp Fin.val_injective)
  have hmark : HasLaw (fun x : StableLevyCanonicalSample => fun i : Fin k => x i.val)
      (Measure.pi (fun _ : Fin k => μ)) (stableLevyOriginalIidLaw μ) :=
    iIndepFun.hasLaw_pi (fun i => stableLevyOriginalCoordinate_hasLaw μ i.val)
      ((stableLevyOriginalCoordinate_independent μ).precomp Fin.val_injective)
  have hW : MeasurePreserving (fun w : SourcePoissonGoodClock => fun i : Fin k => w.val i.val)
      (sourcePoissonGoodClockLaw rate) (Measure.pi (fun _ : Fin k => expMeasure rate)) :=
    ⟨measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.val).comp measurable_subtype_coe),hwait.map_eq⟩
  have hM : MeasurePreserving (fun x : StableLevyCanonicalSample => fun i : Fin k => x i.val)
      (stableLevyOriginalIidLaw μ) (Measure.pi (fun _ : Fin k => μ)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val),hmark.map_eq⟩
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  exact hW.prod hM |>.hasLaw

end ProSto.Basics
