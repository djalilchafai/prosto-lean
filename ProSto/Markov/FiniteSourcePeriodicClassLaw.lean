import ProSto.Markov.FiniteSourceRowProbabilityPowers

/-! Source spectral proof: the actual normalized law on C₀ is invariant
under P^d; its successive original kernel laws occupy disjoint cyclic classes. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteSourceClassLimit_supported (C : Set E) (μ : Measure E) :
    periodicClassLimitMeasure C μ Cᶜ=0 := by
  rw [periodicClassLimitMeasure,Measure.smul_apply,
    Measure.restrict_apply (Set.to_countable Cᶜ).measurableSet]
  simp

theorem finiteSourceClassLimit_subtype (C : Set E) (μ : Measure E) :
    periodicSubtypeMeasure C (periodicClassLimitMeasure C μ)=periodicNormalizedClassMeasure C μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [periodicSubtypeMeasure_singleton,periodicNormalizedClassMeasure_singleton,
    periodicClassLimitMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton x.val),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr x.prop)]

theorem finiteSourceClassLimit_skeleton_invariant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (μ : Measure E) (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    sourceKernelLawMeasure (realKernelENN K)
      (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ) (sourceKernelPeriod K z)=
      periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ := by
  have hh := periodicClassLaw_lift_sampled K hK hrow hirr z i
    (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)
    (finiteSourceClassLimit_supported _ μ) 1
  rw [finiteSourceClassLimit_subtype,sourceKernelLawMeasure_invariant _ _
    (periodicClassSkeleton_invariant K hK hrow hirr z i μ hInv),
    periodicNormalizedClassMeasure_lift,one_mul] at hh
  exact hh.symm

theorem finiteSourceClassZero_disjoint_successive (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (ν : Measure E)
    (hs : ν (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0)
    (x : E) (hx : sourcePeriodIndex K hirr z x=⟨0,sourceKernelPeriod_pos K hirr z⟩)
    (n : ℕ) (hn : 0<n) (hnd : n<sourceKernelPeriod K z) :
    sourceKernelLawMeasure (realKernelENN K) ν n {x}=0 := by
  rw [sourceKernelLawMeasure_singleton]
  apply ENNReal.tsum_eq_zero.mpr
  intro y
  by_cases hy : y∈sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩
  · have hz : countableKernelPower (realKernelENN K) n y x=0 := by
      by_contra he
      have hp := (realKernelPower_pos_iff_countableKernelPower_pos K hK
        (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mpr
        (pos_iff_ne_zero.mpr he)
      have hh := sourcePeriodIndex_power K hK hrow hirr z hp
      change sourcePeriodIndex K hirr z y=⟨0,sourceKernelPeriod_pos K hirr z⟩ at hy
      rw [hy,hx] at hh
      simp only [Fin.val_zero,zero_add,Nat.mod_eq_of_lt hnd] at hh
      omega
    simp [hz]
  · simp [periodicSupported_atom_zero _ ν hs y hy]

end ProSto.Markov
