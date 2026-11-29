import ProSto.Markov.TotalVariationSourceContraction
import ProSto.Appendices.SourceTotalVariationProbabilityBound
import ProSto.Appendices.SourceTotalVariationConvergence

/-! The Markov chapter prints the signed test supremum; symmetric unit tests
give the same value as the absolute supremum used in the appendix. -/
open MeasureTheory Filter Set ProSto.Appendices
open scoped Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem source_markov_signed_test_total_variation (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν = 1/2 * sSup (Set.range fun f : {f : E → ℝ // ∀ x, |f x|≤1} =>
      (∫ x, f.val x ∂μ)-(∫ x, f.val x ∂ν)) ∧
    sourceTotalVariation μ ν ∈ Icc 0 1 ∧ (sourceTotalVariation μ ν=1 ↔
      Disjoint {x | μ {x}≠0} {x | ν {x}≠0}) := by
  let F := {f : E → ℝ // ∀ x, |f x|≤1}
  let pair := fun f : F => (∫ x, f.val x ∂μ)-(∫ x, f.val x ∂ν)
  have bounded : BddAbove (sourceBoundedTestValues μ ν) := by
    rw [sourceBoundedTestValues_eq]
    refine ⟨∑' x, |sourceProbabilityMass μ x-sourceProbabilityMass ν x|,?_⟩
    rintro t ⟨f,rfl⟩
    exact source_countablePairing_difference_bound _ _ f.val (sourceProbabilityMass_hasSum μ)
      (sourceProbabilityMass_hasSum ν) f.property
  have bound' : BddAbove (Set.range pair) := by
    obtain ⟨b,hb⟩ := bounded
    exact ⟨b,fun _ ⟨f,h⟩ => h ▸ (le_abs_self (pair f)).trans (hb ⟨f,rfl⟩)⟩
  have zero : F := ⟨fun _ => 0,fun _ => by simp⟩
  have eq : sSup (sourceBoundedTestValues μ ν)=sSup (Set.range pair) := by
    apply le_antisymm
    · refine csSup_le (s:=sourceBoundedTestValues μ ν) ⟨_,⟨zero,rfl⟩⟩ ?_
      rintro t ⟨f,rfl⟩
      change |pair f|≤_
      by_cases h : 0≤pair f
      · rw [abs_of_nonneg h];exact le_csSup bound' ⟨f,rfl⟩
      · rw [abs_of_neg (lt_of_not_ge h)]
        let g : F := ⟨-f.val,fun x => by simpa using f.property x⟩
        apply le_csSup bound'
        refine ⟨g,?_⟩
        simp only [pair,g,Pi.neg_apply,integral_neg]
        ring
    · refine csSup_le (s:=Set.range pair) ⟨_,zero,rfl⟩ ?_
      rintro _ ⟨f,rfl⟩
      exact (le_abs_self (pair f)).trans (le_csSup bounded ⟨f,rfl⟩)
  refine ⟨?_,sourceTotalVariation_mem_Icc μ ν,(sourceTotalVariation_overlap μ ν).2⟩
  rw [(sourceTotalVariation_duality μ ν).1,eq]
  change sSup (Set.range pair)/2=1/2*sSup (Set.range pair)
  ring

theorem source_markov_tv_iff_weak [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]
    (μ : Measure E) (μn : ℕ → Measure E) [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (μn n)] :
    Tendsto (fun n => sourceTotalVariation (μn n) μ) atTop (𝓝 0) ↔
      Tendsto (fun n => (μn n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) :=
  (sourceTotalVariation_convergence_three μ μn).2.symm.trans
    ((sourceTotalVariation_convergence_three μ μn).1.symm.trans (sourceTotalVariation_convergence_weak μ μn))

end ProSto.Markov
