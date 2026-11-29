import ProSto.Markov.CvLoiPerFullSourceTheorem
import ProSto.Markov.SourcePeriodSkeletonProofSteps

/-! The classes and restricted aperiodic chain in the periodic convergence corollary. -/
open MeasureTheory Filter ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem periodic_equilibrium_classes (K : E → E → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let C := sourcePeriodClass K hi z
    (∀ x, ∃! i, x ∈ C i) ∧ (⋃ i, C i) = Set.univ ∧
    ∀ i, (C i).Nonempty ∧ (∀ x∈C i, C i = {y | (sourcePeriodCommunicationSetoid K hn hr hi z).r x y}) ∧
      0 < μ (C i) ∧ IsProbabilityMeasure (periodicClassLimitMeasure (C i) μ) ∧
      periodicClassLimitMeasure (C i) μ = (μ (C i))⁻¹ • μ.restrict (C i) := by
  intro C
  have classes := source_period_fibers_are_skeleton_classes K hn hr hi z
  have part := sourcePeriodClasses_partition K hi z
  refine ⟨part.1,part.2.1,fun i => ?_⟩
  have pos := periodicClass_positive_mass K hn hr hi z i μ inferInstance inv
  exact ⟨classes.1 i,classes.2 i,pos,periodicClassLimitMeasure_probability _ _ inferInstance pos,rfl⟩

theorem periodic_equilibrium_restricted_chain (K : E → E → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hi : RealKernelIrreducible K) (z : E)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (i : Fin (sourceKernelPeriod K z)) :
    let C := sourcePeriodClass K hi z i
    let Q := periodicClassSkeleton K hi z i
    let L := periodicClassRealKernel K hi z i
    let μi := periodicNormalizedClassMeasure C μ
    RealKernelIrreducible L ∧ (∀ x,sourceKernelPeriod L x=1) ∧ IsProbabilityMeasure μi ∧
      InvariantENNWeight Q (fun x => μi {x}) ∧
      (∀ x,canonicalMeanReturnTime Q (periodicClassSkeleton_rows K hn hr hi z i) x<⊤) ∧
      ∀ ν : Measure E, IsProbabilityMeasure ν → ν Cᶜ=0 →
        Tendsto (fun n => sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z))
          (periodicClassLimitMeasure C μ)) atTop (𝓝 0) := by
  intro C Q L μi
  exact ⟨periodicClassRealKernel_irreducible K hn hr hi z i,periodicClassRealKernel_period_one K hn hr hi z i,
    periodicNormalizedClassMeasure_probability _ _ inferInstance (periodicClass_positive_mass K hn hr hi z i μ inferInstance inv),
    periodicClassSkeleton_invariant K hn hr hi z i μ inv,periodicClassSkeleton_positiveRecurrent K hn hr hi z i μ inferInstance inv,
    periodicClassLaw_totalVariation_tendsto K hn hr hi z i μ inferInstance inv⟩

end ProSto.Markov
