import ProSto.Brownian.SourceBrownianProgressiveRepresentative
import ProSto.Brownian.SourceBrownianStoppedPath
import Mathlib.Order.WithBot

/-! The provable stopping-field measurability assertion under the source's
almost-sure continuity convention: the actual B_T has a representative
measurable in the literal stopping sigma-algebra. Raw B_T need not itself
be measurable on an incomplete ambient space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem sourceBrownian_mathlib_stoppingSigma_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    hT.measurableSpace ≤ sourcePoissonStoppingSigma F T hT := by
  intro A hA
  exact ⟨hT.measurableSpace_le A hA, hA.2⟩

theorem sourceBrownianStoppedValue_aestronglyMeasurable_stopping
    {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace V]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → V)
    (hadapt : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) P := by
  classical
  let B' := sourceBrownianProgressiveRepresentative B
  have hp := sourceBrownianProgressiveRepresentative_progressive F B hadapt
  have hm := (measurable_stoppedValue hp hT).mono (sourceBrownian_mathlib_stoppingSigma_le F T hT) le_rfl
  have hfin : MeasurableSet[sourcePoissonStoppingSigma F T hT] {ω | T ω < ∞} := by
    apply sourceBrownian_mathlib_stoppingSigma_le F T hT
    simpa only [Set.univ_inter] using sourcePoisson_stoppingSigma_finite_transfer F T hT univ MeasurableSet.univ
  let g := {ω | T ω < ∞}.indicator (stoppedValue B' T)
  have hg : Measurable[sourcePoissonStoppingSigma F T hT] g := hm.indicator hfin
  refine ⟨g, hg.stronglyMeasurable, ?_⟩
  filter_upwards [hc] with ω hω
  by_cases hf : T ω = ∞
  · simp [sourceBrownianStoppedValue, sourceBrownianStoppedFuture, hf, g]
  · have heq : (T ω).untopA = (T ω).toNNReal := by
      exact congrArg (fun x : ℝ≥0∞ => x.untopA) (ENNReal.coe_toNNReal hf).symm
    have hgω : g ω = stoppedValue B' T ω :=
      Set.indicator_of_mem (show ω ∈ {ω | T ω < ∞} from lt_top_iff_ne_top.mpr hf) _
    rw [hgω]
    change (if T ω = ∞ then 0 else B ((T ω).toNNReal+0) ω) = B' (T ω).untopA ω
    rw [ite_eq_right hf, add_zero, heq]
    exact (sourceBrownianProgressiveRepresentative_eq_of_continuous B ω hω _).symm

end ProSto.Brownian
