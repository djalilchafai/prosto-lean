import ProSto.Brownian.EnglishStrongMarkovStatePath
import ProSto.Brownian.WienerSourceCanonicalBrownian

/-! Literal point conditioning for the archived French strong Markov theorem:
the conditioned future does not have a probability law at a null state, even
for the deterministic stop zero on canonical one-dimensional Wiener space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem archived_stopped_state_null_path_law :
    let P := sourceWienerMeasure 1
    let B := sourceWienerEvaluation 1
    let T : SourceWienerPath 1 → ℝ≥0∞ := fun _ => 0
    let D := {ω | T ω < ∞ ∧ sourceBrownianStoppedValue B T ω = 1}
    IsStoppingTime (sourceWienerFiltration 1) T ∧ P D = 0 ∧ cond P D = 0 ∧
      ¬HasLaw (sourceBrownianStoppedFuture B T) (P.map (fun ω t => 1+B t ω)) (cond P D) := by
  let P := sourceWienerMeasure 1
  let B := sourceWienerEvaluation 1
  let T : SourceWienerPath 1 → ℝ≥0∞ := fun _ => 0
  let D := {ω | T ω < ∞ ∧ sourceBrownianStoppedValue B T ω = 1}
  have hnull : ∀ᵐ ω ∂P, ω ∉ D := by
    filter_upwards [(sourceWiener_canonical_Brownian 1).zero_ae] with ω hω
    change ¬ (T ω < ∞ ∧ sourceBrownianStoppedValue B T ω = 1)
    intro h
    have he := congrFun h.2 0
    simp [T,B,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,hω] at he
  have hz : P D = 0 := by
    have hz' := ae_iff.mp hnull
    simpa only [not_not, ofPred_mem_eq] using hz'
  have hcond : cond P D = 0 := by simp [ProbabilityTheory.cond,hz]
  have hm : Measurable (fun ω t => 1 + B t ω) :=
    Measurable.of_eval fun t => measurable_const.add (sourceWienerEvaluation_measurable 1 t)
  refine ⟨isStoppingTime_const _ _,hz,hcond,fun h => ?_⟩
  have he := congrArg (fun μ : Measure (ℝ≥0 → Fin 1 → ℝ) => μ univ) h.map_eq
  change (Measure.map _ (cond P D)) univ = (P.map (fun ω t => 1 + B t ω)) univ at he
  rw [hcond,Measure.map_zero,Measure.map_apply hm MeasurableSet.univ,preimage_univ] at he
  change 0 = P univ at he
  rw [measure_univ] at he
  exact zero_ne_one he

end ProSto.Brownian
