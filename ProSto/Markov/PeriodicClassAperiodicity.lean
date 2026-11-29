import ProSto.Markov.PeriodicClassSkeletonKernel

/-! The restricted real P^d is genuinely stochastic, irreducible, and of
actual return-time gcd one. Consecutive eventual returns prove the last fact. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def periodicClassRealKernel (K : E → E → ℝ) (hirr : RealKernelIrreducible K)
    (z : E) (i : Fin (sourceKernelPeriod K z)) :
    sourcePeriodClass K hirr z i → sourcePeriodClass K hirr z i → ℝ :=
  fun x y => realKernelPower K (sourceKernelPeriod K z) x y

theorem periodicClassRealKernel_nonneg (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x y : sourcePeriodClass K hirr z i) : 0≤periodicClassRealKernel K hirr z i x y :=
  ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 _ _ _).1

theorem periodicClassRealKernel_enn (K : E → E → ℝ)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z)) :
    realKernelENN (periodicClassRealKernel K hirr z i)=periodicClassSkeleton K hirr z i := rfl

theorem periodicClassRealKernel_rows (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x : sourcePeriodClass K hirr z i) : (∑' y,periodicClassRealKernel K hirr z i x y)=1 := by
  have hh := congrArg ENNReal.toReal (periodicClassSkeleton_rows K hK hrow hirr z i x)
  change (∑' y,ENNReal.ofReal (periodicClassRealKernel K hirr z i x y)).toReal=1 at hh
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
  simpa only [ENNReal.toReal_ofReal (periodicClassRealKernel_nonneg K hK hrow hirr z i _ _)] using hh

theorem periodicClassRealKernel_eventual (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x y : sourcePeriodClass K hirr z i) :
    ∃ r,∀ n,r≤n → 0<realKernelPower (periodicClassRealKernel K hirr z i) n x y := by
  obtain ⟨r,hr⟩ := periodicClassSkeleton_eventual K hK hrow hirr z i x y
  refine ⟨r,fun n hn => ?_⟩
  apply (realKernelPower_pos_iff_countableKernelPower_pos _
    (periodicClassRealKernel_nonneg K hK hrow hirr z i)
    (realKernelPower_bounds_and_convolution_summable _
      (periodicClassRealKernel_nonneg K hK hrow hirr z i)
      (periodicClassRealKernel_rows K hK hrow hirr z i)).2 _ _ _).mpr
  exact hr n hn

theorem periodicClassRealKernel_irreducible (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z)) :
    RealKernelIrreducible (periodicClassRealKernel K hirr z i) := by
  intro x y
  obtain ⟨r,hr⟩ := periodicClassRealKernel_eventual K hK hrow hirr z i x y
  exact ⟨r+1,by omega,hr (r+1) (by omega)⟩

theorem periodicClassRealKernel_period_one (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (x : sourcePeriodClass K hirr z i) :
    sourceKernelPeriod (periodicClassRealKernel K hirr z i) x=1 := by
  let L := periodicClassRealKernel K hirr z i
  have hi := periodicClassRealKernel_irreducible K hK hrow hirr z i
  obtain ⟨r,hr⟩ := periodicClassRealKernel_eventual K hK hrow hirr z i x x
  have hd := (sourceKernelPeriod_gcd L hi x (sourceKernelPeriod L x)).mpr dvd_rfl
  have h₁ : sourceKernelPeriod L x∣r+1 := hd _ ⟨by omega,hr _ (by omega)⟩
  have h₂ : sourceKernelPeriod L x∣r+2 := hd _ ⟨by omega,hr _ (by omega)⟩
  have hh : sourceKernelPeriod L x∣1 := by
    have ht := Nat.dvd_sub h₂ h₁
    simpa using ht
  exact Nat.dvd_one.mp hh

end ProSto.Markov
