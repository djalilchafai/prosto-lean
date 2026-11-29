import ProSto.Markov.FiniteSourceCyclicLawEigenvectors
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Constructing the class law from finite irreducibility removes all
invariant-law premises from the original roots-of-unity conclusion. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem finiteSource_real_irreducible_enn (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) :
    ∀ x y,∃ n,0<n ∧ 0<countableKernelPower (realKernelENN K) n x y := by
  intro x y
  obtain ⟨n,hn,hp⟩ := hirr x y
  exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mp hp⟩

theorem finiteSource_roots_in_spectrum (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (ζ : ℂ) (hζ : ζ^(sourceKernelPeriod K z)=1) :
    ζ∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  letI : MeasurableSpace E := ⊤
  letI : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  obtain ⟨π,hπ,_⟩ := (finite_irreducible_positiveRecurrent (realKernelENN K)
    (sourcePeriodENN_rows K hK hrow) (finiteSource_real_irreducible_enn K hK hrow hirr) z).2.2
  let μ : Measure E := Measure.sum fun x => π x • Measure.dirac x
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact hπ.2
  have hi : InvariantENNWeight (realKernelENN K) (fun x => μ {x}) := by
    simpa only [μ,Measure.sum_smul_dirac_singleton] using hπ.1
  exact finiteSource_roots_in_spectrum_of_invariant K hK hrow hirr z μ hμ hi ζ hζ

def finiteSourcePeriodRoot (d k : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I*(k : ℂ)/(d : ℂ))

theorem finiteSourcePeriodRoot_power (d k : ℕ) (hd : 0<d) :
    (finiteSourcePeriodRoot d k)^d=1 := by
  rw [finiteSourcePeriodRoot,← Complex.exp_nat_mul]
  have he : (d : ℂ)*(2*Real.pi*Complex.I*(k : ℂ)/(d : ℂ))=
      2*Real.pi*Complex.I*((d*k : ℕ) : ℂ)/(d : ℂ) := by push_cast; ring
  rw [he]
  exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hd.ne').mpr (dvd_mul_right d k)

theorem finiteSourcePeriodRoot_one_iff (d : ℕ) (hd : 0<d) :
    finiteSourcePeriodRoot d 1=1 ↔ d=1 := by
  rw [finiteSourcePeriodRoot,Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hd.ne',Nat.dvd_one]

end ProSto.Markov
