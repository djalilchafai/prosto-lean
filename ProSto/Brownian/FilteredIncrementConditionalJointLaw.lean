import ProSto.Brownian.FilteredIncrementRectangleFactorization
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi

/-! Joint conditional laws of finite ordered increments, derived from each
increment's independence of its past. This supplies the deterministic weak
Markov finite-dimensional contract from `bmfiltr(ii)`. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Brownian

theorem filtered_increment_conditional_joint_law
    {Ω I V : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder I] [Fintype I]
    [MeasurableSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : I → MeasurableSpace Ω) (X : I → Ω → V)
    (hm : ∀ i, m i ≤ mΩ) (hX : ∀ i, Measurable (X i))
    (hind : ∀ i, Indep (MeasurableSpace.comap (X i) inferInstance) (m i) P)
    (hpast : ∀ i j, j < i → Measurable[m i] (X j))
    (A : Set Ω) (hAm : MeasurableSet A) (hA : ∀ i, MeasurableSet[m i] A)
    (hpos : P A ≠ 0) :
    HasLaw (fun ω i => X i ω) (Measure.pi (fun i => P.map (X i)))
      (ProbabilityTheory.cond P A) := by
  classical
  have hvec : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  refine ⟨hvec.aemeasurable, ?_⟩
  apply (Measure.pi_eq _).symm
  intro D hD
  rw [Measure.map_apply hvec (MeasurableSet.univ_pi hD)]
  have he : (fun ω i => X i ω) ⁻¹' (Set.pi Set.univ D) = ⋂ i ∈ (Finset.univ : Finset I), X i ⁻¹' D i := by
    ext ω
    simp
  rw [he, cond_apply hAm]
  rw [filtered_increment_rectangle_factorization P m X hind hpast A hA _ D hD]
  simp_rw [Measure.map_apply (hX _) (hD _)]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P A), one_mul]

end ProSto.Brownian
