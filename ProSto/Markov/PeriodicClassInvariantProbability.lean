import ProSto.Markov.PeriodicClassAperiodicity

/-! Normalizing the original invariant probability on an actual periodic
class gives an invariant probability for the actual restricted P^d. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem periodicClass_positive_mass (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    0<μ (sourcePeriodClass K hirr z i) := by
  obtain ⟨x,hx⟩ := sourcePeriodClass_nonempty K hK hrow hirr z i
  have hi : ∀ u v,∃ n,0<n ∧ 0<countableKernelPower (realKernelENN K) n u v := by
    intro u v
    obtain ⟨n,hn,hp⟩ := hirr u v
    exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K hK
      (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mp hp⟩
  have hp := invariantENNWeight_pos_of_irreducible (realKernelENN K) (fun y => μ {y}) hInv
    (probabilityENNWeight_finite_nonzero _ (probabilityMeasure_atom_sum μ hμ)).2 hi x
  exact lt_of_lt_of_le hp (measure_mono (Set.singleton_subset_iff.mpr hx))

theorem periodicNormalizedClassMeasure_singleton (C : Set E) (μ : Measure E) (x : C) :
    periodicNormalizedClassMeasure C μ {x}=(μ C)⁻¹*μ {x.val} := by
  rw [periodicNormalizedClassMeasure,Measure.smul_apply,smul_eq_mul,periodicSubtypeMeasure_singleton]

theorem periodicClassSkeleton_invariant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (μ : Measure E) (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    InvariantENNWeight (periodicClassSkeleton K hirr z i)
      (fun x => periodicNormalizedClassMeasure (sourcePeriodClass K hirr z i) μ {x}) := by
  intro y
  simp_rw [periodicNormalizedClassMeasure_singleton]
  calc
    (∑' x,periodicClassSkeleton K hirr z i x y *
      ((μ (sourcePeriodClass K hirr z i))⁻¹*μ {x.val})) =
      (μ (sourcePeriodClass K hirr z i))⁻¹ *
        ∑' x : sourcePeriodClass K hirr z i,sourcePeriodSkeleton K z x y*μ {x.val} := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      change sourcePeriodSkeleton K z x y * _ = _
      ac_rfl
    _ = (μ (sourcePeriodClass K hirr z i))⁻¹ * μ {y.val} := by
      congr 1
      rw [tsum_subtype_eq_of_support_subset (s := sourcePeriodClass K hirr z i)
        (f := fun x : E => sourcePeriodSkeleton K z x y*μ {x})]
      · rw [sourcePeriodSkeleton_eq K hK hrow z]
        exact invariantENNWeight_kernelPower _ _ hInv _ y
      · intro x hx
        by_contra hn
        have hz : sourcePeriodSkeleton K z x y=0 :=
          periodicSkeleton_cross_class_zero K hK hrow hirr z x y
            (fun he => hn (he.trans y.prop))
        exact hx (by simp [hz])

theorem periodicClassSkeleton_positiveRecurrent (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    ∀ x,canonicalMeanReturnTime (periodicClassSkeleton K hirr z i)
      (periodicClassSkeleton_rows K hK hrow hirr z i) x<⊤ := by
  let μi := periodicNormalizedClassMeasure (sourcePeriodClass K hirr z i) μ
  have hp : IsProbabilityMeasure μi := periodicNormalizedClassMeasure_probability _ μ hμ
    (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
  have hi : ∀ u v,∃ n,0<n ∧ 0<countableKernelPower (periodicClassSkeleton K hirr z i) n u v := by
    intro u v
    obtain ⟨r,hr⟩ := periodicClassSkeleton_eventual K hK hrow hirr z i u v
    exact ⟨r+1,by omega,hr _ (by omega)⟩
  exact fun x => (irreducible_invariantProbability_positiveRecurrent _
    (periodicClassSkeleton_rows K hK hrow hirr z i) (fun x => μi {x})
    (periodicClassSkeleton_invariant K hK hrow hirr z i μ hInv)
    (probabilityMeasure_atom_sum μi hp) hi).2 x |>.1

end ProSto.Markov
