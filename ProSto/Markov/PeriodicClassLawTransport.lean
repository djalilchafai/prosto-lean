import ProSto.Markov.PeriodicClassInvariantProbability

/-! Actual class laws, their inclusion in E, and the original sampled laws
are identified by singleton measures, including states outside the class. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem periodicSupported_atom_zero (C : Set E) (ν : Measure E) (hs : ν Cᶜ=0)
    (x : E) (hx : x∉C) : ν {x}=0 := by
  exact le_antisymm (by simpa only [hs] using (measure_mono (μ := ν)
    (Set.singleton_subset_iff.mpr hx : {x}⊆Cᶜ))) bot_le

theorem periodicLift_singleton_mem (C : Set E) (ν : Measure C) (y : C) :
    Measure.map (Subtype.val : C → E) ν {y.val}=ν {y} := by
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y.val)]
  congr 1
  ext x
  simp [Subtype.ext_iff]

theorem periodicLift_singleton_not_mem (C : Set E) (ν : Measure C) (y : E) (hy : y∉C) :
    Measure.map (Subtype.val : C → E) ν {y}=0 := by
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
  have hh : (Subtype.val : C → E) ⁻¹' {y}=∅ := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
    exact fun he => hy (he ▸ x.prop)
  simp [hh]

theorem periodicRestrictedLaw_lift (A : E → E → ℝ≥0∞) (C : Set E)
    (hclosed : ∀ x∈C,∀ y,y∉C → A x y=0)
    (ν : Measure E) (hs : ν Cᶜ=0) (n : ℕ) :
    Measure.map (Subtype.val : C → E)
      (sourceKernelLawMeasure (sourceRestrictedKernel A C) (periodicSubtypeMeasure C ν) n)=
      sourceKernelLawMeasure A ν n := by
  apply Measure.ext_of_singleton
  intro y
  rw [sourceKernelLawMeasure_singleton]
  by_cases hy : y∈C
  · rw [show Measure.map (Subtype.val : C → E)
        (sourceKernelLawMeasure (sourceRestrictedKernel A C) (periodicSubtypeMeasure C ν) n) {y}=
        sourceKernelLawMeasure (sourceRestrictedKernel A C) (periodicSubtypeMeasure C ν) n {⟨y,hy⟩}
        from periodicLift_singleton_mem C _ ⟨y,hy⟩,
      sourceKernelLawMeasure_singleton]
    simp_rw [periodicSubtypeMeasure_singleton,sourceRestrictedKernel_power A C hclosed]
    apply tsum_subtype_eq_of_support_subset (s := C)
      (f := fun x : E => ν {x}*countableKernelPower A n x y)
    intro x hx
    by_contra hn
    exact hx (by simp [periodicSupported_atom_zero C ν hs x hn])
  · rw [periodicLift_singleton_not_mem C _ y hy]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : x∈C
    · simp [sourceKernel_power_zero_outside A C hclosed x hx n y hy]
    · simp [periodicSupported_atom_zero C ν hs x hx]

theorem periodicSkeletonLaw_sampled (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (z : E) (ν : Measure E) (n : ℕ) :
    sourceKernelLawMeasure (sourcePeriodSkeleton K z) ν n=
      sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z) := by
  apply Measure.ext_of_singleton
  intro y
  simp only [sourceKernelLawMeasure_singleton,sourcePeriodSkeleton_eq K hK hrow z,
    sourcePeriod_countable_power_mul,Nat.mul_comm (sourceKernelPeriod K z) n]

theorem periodicClassLaw_lift_sampled (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (ν : Measure E) (hs : ν (sourcePeriodClass K hirr z i)ᶜ=0) (n : ℕ) :
    Measure.map (Subtype.val : sourcePeriodClass K hirr z i → E)
      (sourceKernelLawMeasure (periodicClassSkeleton K hirr z i)
        (periodicSubtypeMeasure (sourcePeriodClass K hirr z i) ν) n)=
      sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z) := by
  rw [periodicClassSkeleton,periodicRestrictedLaw_lift _ _
    (periodicSkeleton_class_closed K hK hrow hirr z i) ν hs,
    periodicSkeletonLaw_sampled K hK hrow z]

end ProSto.Markov
