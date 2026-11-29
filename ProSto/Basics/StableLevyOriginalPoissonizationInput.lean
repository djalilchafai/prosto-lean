import ProSto.Basics.StableLevyOriginalLargeJumpMixtureLaw
import ProSto.Basics.StableLevyCompoundPoissonPathModel

/-! An independent exponential clock is adjoined to the arbitrary
original iid space. The actual original large-mark array maps to the
constructed compound input, with its iid law derived from the original
independence and marginal laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyOriginalPoissonizationInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ) : Measure (SourcePoissonGoodClock × Ω) := (sourcePoissonGoodClockLaw r).prod P

theorem stableLevyOriginalPoissonizationInput_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (stableLevyOriginalPoissonizationInput P r) := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  unfold stableLevyOriginalPoissonizationInput
  infer_instance

def stableLevyOriginalLargeMarkArray {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) : StableLevyCanonicalSample :=
  fun k => stableLevyOriginalLargeTransform a ε n (X k ω)

theorem stableLevyOriginalLargeMarkArray_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalLargeMarkArray X a ε n) :=
  measurable_pi_iff.mpr (fun k => (stableLevyOriginalLargeTransform_measurable a ε n).comp (hm k))

theorem stableLevyOriginalLargeMarkArray_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    MeasurePreserving (stableLevyOriginalLargeMarkArray X a ε n) P
      (stableLevyOriginalIidLaw (stableLevyOriginalLargeTransformLaw μ a ε n)) := by
  have hmap (k : ℕ) : P.map (fun ω => stableLevyOriginalLargeTransform a ε n (X k ω)) =
      stableLevyOriginalLargeTransformLaw μ a ε n := by
    change P.map (stableLevyOriginalLargeTransform a ε n ∘ X k) = _
    rw [← Measure.map_map (stableLevyOriginalLargeTransform_measurable a ε n) (hm k),(hl k).map_eq]
    rfl
  have hind : iIndepFun (fun k ω => stableLevyOriginalLargeTransform a ε n (X k ω)) P :=
    hi.comp (fun _ => stableLevyOriginalLargeTransform a ε n) (fun _ => stableLevyOriginalLargeTransform_measurable a ε n)
  refine ⟨stableLevyOriginalLargeMarkArray_measurable X hm a ε n,?_⟩
  have hh := (iIndepFun_iff_map_fun_eq_infinitePi_map₀
    (stableLevyOriginalLargeMarkArray_measurable X hm a ε n).aemeasurable).mp hind
  change P.map (stableLevyOriginalLargeMarkArray X a ε n) =
    Measure.infinitePi (fun k => P.map (fun ω => stableLevyOriginalLargeTransform a ε n (X k ω))) at hh
  simp_rw [hmap] at hh
  exact hh

def stableLevyOriginalPoissonizationMap {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : SourcePoissonGoodClock × Ω) : StableLevyCompoundPathSample :=
  (ω.1,stableLevyOriginalLargeMarkArray X a ε n ω.2)

theorem stableLevyOriginalPoissonizationMap_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (stableLevyOriginalPoissonizationMap X a ε n)
      (stableLevyOriginalPoissonizationInput P r)
      (stableLevyCompoundPathInput (stableLevyOriginalLargeTransformLaw μ a ε n) r) := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  exact (MeasurePreserving.id (sourcePoissonGoodClockLaw r)).prod
    (stableLevyOriginalLargeMarkArray_measurePreserving P X hm μ hi hl a ε n)

end ProSto.Basics
