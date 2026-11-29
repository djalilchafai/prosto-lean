import ProSto.Markov.PeriodicClassMeasureTransport
import ProSto.Markov.PeriodSourceTheorem

/-! The actual restriction of P^d to one of its actual periodic classes.
No class transition or eventual positivity is supplied as a premise. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem periodicSkeleton_cross_class_zero (K : E → E → ℝ)
    (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z x y : E)
    (hne : sourcePeriodIndex K hirr z x≠sourcePeriodIndex K hirr z y) :
    sourcePeriodSkeleton K z x y=0 := by
  by_contra hn
  apply hne
  apply (sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y).mp
  refine ⟨1,by omega,?_⟩
  simpa only [countableKernelPower_one] using pos_iff_ne_zero.mpr hn

theorem periodicSkeleton_class_closed (K : E → E → ℝ)
    (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z)) :
    ∀ x∈sourcePeriodClass K hirr z i,∀ y,y∉sourcePeriodClass K hirr z i →
      sourcePeriodSkeleton K z x y=0 := by
  intro x hx y hy
  exact periodicSkeleton_cross_class_zero K hK hrow hirr z x y (fun he => hy (he.symm.trans hx))

def periodicClassSkeleton (K : E → E → ℝ) (hirr : RealKernelIrreducible K)
    (z : E) (i : Fin (sourceKernelPeriod K z)) :
    sourcePeriodClass K hirr z i → sourcePeriodClass K hirr z i → ℝ≥0∞ :=
  sourceRestrictedKernel (sourcePeriodSkeleton K z) (sourcePeriodClass K hirr z i)

theorem periodicClassSkeleton_rows (K : E → E → ℝ)
    (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x : sourcePeriodClass K hirr z i) :
    (∑' y,periodicClassSkeleton K hirr z i x y)=1 := by
  change (∑' y : sourcePeriodClass K hirr z i, sourcePeriodSkeleton K z x y)=1
  rw [tsum_subtype_eq_of_support_subset]
  · exact sourcePeriodSkeleton_stochastic K hK hrow z x
  · intro y hy
    by_contra hn
    exact hy (periodicSkeleton_class_closed K hK hrow hirr z i x x.prop y hn)

theorem periodicClassSkeleton_power (K : E → E → ℝ)
    (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (n : ℕ) (x y : sourcePeriodClass K hirr z i) :
    countableKernelPower (periodicClassSkeleton K hirr z i) n x y=
      countableKernelPower (realKernelENN K) (n*sourceKernelPeriod K z) x y := by
  rw [periodicClassSkeleton,sourceRestrictedKernel_power _ _
    (periodicSkeleton_class_closed K hK hrow hirr z i),
    sourcePeriodSkeleton_eq K hK hrow z,sourcePeriod_countable_power_mul,Nat.mul_comm]

theorem periodicClassSkeleton_eventual (K : E → E → ℝ)
    (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x y : sourcePeriodClass K hirr z i) :
    ∃ r,∀ n,r≤n → 0<countableKernelPower (periodicClassSkeleton K hirr z i) n x y := by
  obtain ⟨r,hr⟩ := sourcePeriodClass_eventual K hK hrow hirr z x y (x.prop.trans y.prop.symm)
  refine ⟨r,fun n hn => ?_⟩
  rw [periodicClassSkeleton_power K hK hrow hirr z i]
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mp (hr n hn)

end ProSto.Markov
