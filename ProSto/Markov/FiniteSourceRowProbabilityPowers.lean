import ProSto.Markov.PeriodicClassConvergence

/-! Finite real row powers are the atoms of the actual kernel-action laws. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

def finiteSourceRowPower (K : E → E → ℝ) (p : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ∑ y,p y*realKernelPower K n y x

theorem finiteSourceRowPower_zero (K : E → E → ℝ) (p : E → ℝ) :
    finiteSourceRowPower K p 0=p := by ext x; simp [finiteSourceRowPower,realKernelPower,mul_ite]

theorem finiteSourceRowPower_succ (K : E → E → ℝ) (p : E → ℝ) (n : ℕ) (x : E) :
    (∑ y,K y x*finiteSourceRowPower K p n y)=finiteSourceRowPower K p (n+1) x := by
  simp only [finiteSourceRowPower,realKernelPower,realKernelComp,tsum_fintype]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteSourceRowPower_eq_law_atom (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (n : ℕ) (x : E) :
    finiteSourceRowPower K (fun y => (ν {y}).toReal) n x=
      (sourceKernelLawMeasure (realKernelENN K) ν n {x}).toReal := by
  rw [sourceKernelLawMeasure_singleton]
  letI := hν
  have hp (y : E) : countableKernelPower (realKernelENN K) n y x≠⊤ := by
    rw [← ofReal_realKernelPower_eq_countableKernelPower K hK
      (realKernelPower_bounds_and_convolution_summable K hK hrow).2]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top (measure_ne_top ν {y}) (hp y))]
  simp only [finiteSourceRowPower,tsum_fintype,ENNReal.toReal_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← ofReal_realKernelPower_eq_countableKernelPower K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2,
    ENNReal.toReal_ofReal ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 _ _ _).1]

end ProSto.Markov
