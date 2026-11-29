import ProSto.Basics.SourceConvergenceModesOrder
import ProSto.Basics.SourceConvergenceConverses

/-! Almost sure convergence is not metrizable in general, ch-rappels.tex
lines 407–408. -/
open MeasureTheory Filter
open scoped Topology
namespace ProSto.Basics
universe u

/-- On a single concrete probability space, no encoding into a topological
space can detect almost sure convergence to zero by ordinary convergence to
one point. This includes metrics on equivalence classes of random variables. -/
theorem source_almost_sure_convergence_not_metrizable :
    ∃ P : Measure (ℕ → ℕ), IsProbabilityMeasure P ∧
      ∀ (T : Type u) [TopologicalSpace T] (encode : ((ℕ → ℕ) → ℝ) → T) (z : T),
        ¬ ∀ (F : ℕ → (ℕ → ℕ) → ℝ), (∀ n, Measurable (F n)) →
          (Tendsto (fun n => encode (F n)) atTop (𝓝 z) ↔
            ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0)) := by
  obtain ⟨P,X,prob,hm,_,mean,bad⟩ := convergence_modes_mean_without_ae
  refine ⟨P,prob,?_⟩
  intro T _ encode z h
  have hp := (convergence_relations_independent P X 0 hm measurable_const
    (p:=1) (q:=1) le_rfl le_rfl).2.1 (mean 1 zero_lt_one)
  have conv : TendstoInMeasure P X atTop 0 := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    simpa only [SourceProbabilityConverges,Real.dist_eq] using hp
  have ht : Tendsto (fun n => encode (X n)) atTop (𝓝 z) := by
    apply tendsto_of_subseq_tendsto
    intro ns hn
    obtain ⟨ms,_,a⟩ := (conv.comp hn).exists_seq_tendsto_ae
    exact ⟨ms,(h (fun n => X (ns (ms n))) (fun n => hm _)).mpr a⟩
  have impossible := ((h X hm).mp ht).and bad
  obtain ⟨ω,yes,no⟩ := impossible.exists
  exact no yes

end ProSto.Basics
