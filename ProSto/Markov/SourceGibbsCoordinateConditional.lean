import ProSto.Markov.SourceMetropolisUniformUpdate
import Mathlib.Probability.Distributions.Uniform

/-! Conditional resampling of one coordinate in the archived Gibbs sampler. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {F Ω : Type*} [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F]
  [MeasurableSpace Ω] {d : ℕ}

def gibbsDeletedCoordinate (i : Fin d) (x : Fin d → F) : {j : Fin d // j ≠ i} → F := fun j => x j
def gibbsCoordinateFiber (i : Fin d) (x : Fin d → F) : Set (Fin d → F) :=
  {v | gibbsDeletedCoordinate i v = gibbsDeletedCoordinate i x}
def gibbsConditionalCoordinate (μ : Measure (Fin d → F)) (i : Fin d) (x : Fin d → F) : Measure F :=
  (μ[|gibbsCoordinateFiber i x]).map (fun v => v i)

/-- Conditioning on the observed complementary coordinates in the original
space yields exactly the target's conditional coordinate measure. -/
theorem gibbs_original_conditional_coordinate (μ : Measure (Fin d → F)) [IsProbabilityMeasure μ]
    (positive : ∀ x, 0 < μ {x}) (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → Fin d → F) (mV : Measurable V) (law : P.map V = μ) (i : Fin d) (x : Fin d → F) :
    let H := gibbsCoordinateFiber i x
    (∀ v, v ∈ H ↔ ∀ j, j ≠ i → v j = x j) ∧ 0 < P (V ⁻¹' H) ∧
      IsProbabilityMeasure (gibbsConditionalCoordinate μ i x) ∧
      (P[|V ⁻¹' H]).map (fun ω => V ω i) = gibbsConditionalCoordinate μ i x ∧
      ∀ t : F, gibbsConditionalCoordinate μ i x {t} = (μ H)⁻¹ * μ {Function.update x i t} := by
  classical
  intro H
  have mh : MeasurableSet H := H.to_countable.measurableSet
  have fiber (v) : v ∈ H ↔ ∀ j, j ≠ i → v j = x j :=
    ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext (fun j => h j j.prop)⟩
  have heavy : 0 < μ H := (positive x).trans_le (measure_mono (singleton_subset_iff.mpr ((fiber _).mpr (fun _ _ => rfl))))
  have init : P (V ⁻¹' H) = μ H := (Measure.map_apply mV mh).symm.trans (congrArg (fun a : Measure _ => a H) law)
  letI : IsProbabilityMeasure (μ[|H]) := cond_isProbabilityMeasure heavy.ne'
  have pi : IsProbabilityMeasure (gibbsConditionalCoordinate μ i x) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr (inferInstanceAs (IsProbabilityMeasure (μ[|H])))
  refine ⟨fiber,init.symm ▸ heavy,pi,?_,?_⟩
  · ext S hs
    rw [Measure.map_apply (f := fun ω => V ω i) ((measurable_pi_apply i).comp mV) hs,gibbsConditionalCoordinate,
      Measure.map_apply (measurable_pi_apply i) hs,cond_apply (mV mh),cond_apply mh,init]
    congr 1
    have eq := congrArg (fun measure : Measure (Fin d → F) => measure (H ∩ (fun v => v i) ⁻¹' S)) law
    rwa [Measure.map_apply mV (mh.inter ((measurable_pi_apply i) hs))] at eq
  · intro t
    have event : H ∩ (fun v => v i) ⁻¹' {t} = {Function.update x i t} := by
      ext v
      constructor
      · rintro ⟨hv,ht⟩
        apply funext
        intro j
        by_cases hj : j=i
        · subst j; simpa using ht
        · simpa [Function.update_of_ne hj] using (fiber _).mp hv j hj
      · rintro rfl
        exact ⟨(fiber _).mpr (fun j hj => Function.update_of_ne hj _ _),Function.update_self ..⟩
    rw [gibbsConditionalCoordinate,Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      cond_apply mh,event]

end ProSto.Markov
