import ProSto.Poisson.BernoulliPoissonSourceRareEventPowers
import ProSto.Appendices.SourceTotalVariationConvergence

/-! The actual binomial-to-Poisson law limit invoked in `th:ber-poi`.
Atomwise convergence on the countable state space gives actual weak laws
via the source appendix criterion, with no target convergence assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

theorem sourceRareEvent_binomial_atom_probability (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (ha : 0 < a) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n => (Bin(r n, p n) {k}).toReal) atTop
      (𝓝 ((poissonMeasure (Real.toNNReal a) {k}).toReal)) := by
  change Tendsto (fun n => Bin(r n, p n).real {k}) atTop
    (𝓝 ((poissonMeasure (Real.toNNReal a)).real {k}))
  simp only [binomial_real_singleton, poissonMeasure_real_singleton,
    Real.coe_toNNReal a ha.le]
  exact sourceRareEvent_binomial_atom_limit r p a ha hr hm k

theorem sourceRareEvent_binomial_weak_limit (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (ha : 0 < a) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n => (Bin(r n, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal a)).toProbabilityMeasure) := by
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak _ _).mp
  exact (ProSto.Appendices.sourceTotalVariation_convergence_three _ _).1.mpr
    (sourceRareEvent_binomial_atom_probability r p a ha hr hm)

end ProSto.Poisson
