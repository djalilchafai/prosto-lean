import ProSto.Markov.SourceCesaroMarginalLaws
import ProSto.Markov.CvAperFullSourceTheorem

/-! Cesàro convergence from the ergodic theorem and ordinary convergence under aperiodicity. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω] [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

theorem source_doblin_cesaro_comparison (S : SourceMarkovProcess Ω E) (K : E → E → ℝ)
    (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1) (hir : RealKernelIrreducible K)
    (hs : S.transition = realKernelENN K)
    (positive : ∀ x, canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hk hr) x < ⊤)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    Tendsto (fun n => (sourceCesaroLaw S n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) ∧
    ∀ z, sourceKernelPeriod K z = 1 →
      letI := S.probability
      Tendsto (fun n => (S.measure.map (fun ω => S.trajectory ω n)).toProbabilityMeasure)
        atTop (𝓝 μ.toProbabilityMeasure) := by
  constructor
  · apply source_cesaro_marginal_weak S _ μ (hs ▸ inv)
    intro x y
    obtain ⟨n,hn,hp⟩ := hir x y
    rw [hs]
    exact ⟨n, hn, (realKernelPower_pos_iff_countableKernelPower_pos K hk
      (realKernelPower_bounds_and_convolution_summable K hk hr).2 n x y).mp hp⟩
  · exact fun z h => sourceMarkov_cv_aper_weak_full_source S K hk hr hir z h positive hs μ inferInstance inv

end ProSto.Markov
