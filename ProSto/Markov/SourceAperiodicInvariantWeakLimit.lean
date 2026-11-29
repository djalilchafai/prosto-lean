import ProSto.Markov.CvAperFullSourceTheorem
import ProSto.Markov.SourcePositiveNullInvariantMeasures

/-! An invariant probability is constructed once from the kernel and is the limit
for every initial law and original realization. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω] [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

theorem source_aperiodic_unique_equilibrium_limit (K : E → E → ℝ)
    (hk : ∀ x y, 0≤K x y) (hr : ∀ x, ∑' y,K x y=1) (hir : RealKernelIrreducible K)
    (z : E) (aper : sourceKernelPeriod K z=1)
    (positive : ∀ x, chapterPositiveRecurrent (realKernelENN K) (sourcePeriodENN_rows K hk hr) x) :
    ∃ μ : Measure E, ∃ hμ : IsProbabilityMeasure μ,
      chapterInvariantMeasure (realKernelENN K) μ ∧
      (∀ ν : Measure E, IsProbabilityMeasure ν → chapterInvariantMeasure (realKernelENN K) ν → ν=μ) ∧
      (∀ n, sourceKernelLawMeasure (realKernelENN K) μ n=μ) ∧
      (∀ ν : Measure E, IsProbabilityMeasure ν → Tendsto
        (fun n => ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n) μ)
        atTop (𝓝 0)) ∧
      ∀ (S : SourceMarkovProcess Ω E), S.transition=realKernelENN K →
        letI := hμ
        letI := S.probability
        Tendsto (fun n => (Measure.map (fun ω => S.trajectory ω n) S.measure).toProbabilityMeasure)
          atTop (𝓝 μ.toProbabilityMeasure) := by
  let R := realKernelENN K
  let row := sourcePeriodENN_rows K hk hr
  have hi (x y : E) : sourceKernelLeads R x y := by
    obtain ⟨n,hn,hp⟩ := hir x y
    exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K hk
      (realKernelPower_bounds_and_convolution_summable K hk hr).2 _ _ _).mp hp⟩
  have recurrent : CanonicalKernelRecurrent R row := fun x =>
    (sourceStateRecurrent_iff_actual_return R row x).mp (positive x).1
  have unique : ∃! μ : Measure E, IsProbabilityMeasure μ ∧ chapterInvariantMeasure R μ := by
    rcases (positive_null_invariant_measure_dichotomy R row hi recurrent z).2 with hp|hn
    · exact hp.2.2.1
    · exact ((positive z).2.ne (hn.1 z).2).elim
  obtain ⟨μ,⟨hμ,inv⟩,only⟩ := unique
  exact ⟨μ,hμ,inv,fun ν hp hv => only ν ⟨hp,hv⟩,sourceKernelLawMeasure_invariant _ μ inv.2.2,
    (cv_aper_full_source_theorem K hk hr hir z aper (fun x => (positive x).2) μ hμ inv.2.2).1,
    fun S hs => sourceMarkov_cv_aper_weak_full_source S K hk hr hir z aper (fun x => (positive x).2) hs μ hμ inv.2.2⟩

end ProSto.Markov
