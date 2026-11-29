import ProSto.Markov.FiniteSourcePeriodicClassLaw
import ProSto.Markov.FiniteSourceCyclicFourierVector
import ProSto.Markov.FiniteSourcePerronAbsoluteWeight

/-! The printed nonzero eigenvector is the Fourier sum of the actual laws
μ₀P^r, with μ₀ the original invariant law normalized on C₀. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteSource_roots_in_spectrum_of_invariant (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (ζ : ℂ) (hζ : ζ^(sourceKernelPeriod K z)=1) :
    ζ∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  let d := sourceKernelPeriod K z
  have hd : 0<d := sourceKernelPeriod_pos K hirr z
  let i : Fin d := ⟨0,hd⟩
  let C := sourcePeriodClass K hirr z i
  let ν := periodicClassLimitMeasure C μ
  have hν : IsProbabilityMeasure ν := periodicClassLimitMeasure_probability C μ hμ
    (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
  have hs : ν Cᶜ=0 := finiteSourceClassLimit_supported C μ
  let p := finiteSourceRowPower K (fun x => (ν {x}).toReal)
  have hcycle : p d=p 0 := by
    ext x
    rw [show p 0 x=(ν {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x]
    rw [show p d x=(sourceKernelLawMeasure (realKernelENN K) ν d {x}).toReal from
      finiteSourceRowPower_eq_law_atom K hK hrow ν hν d x,
      finiteSourceClassLimit_skeleton_invariant K hK hrow hirr z i μ hInv]
  have hstep : ∀ r x,(∑ y,K y x*p r y)=p (r+1) x := finiteSourceRowPower_succ K _
  have hω : (ζ⁻¹)^d=1 := by rw [inv_pow,hζ,inv_one]
  have hζne : ζ≠0 := by intro he; rw [he,zero_pow hd.ne'] at hζ; exact zero_ne_one hζ
  let v := finiteSourceCyclicFourierVector p d (ζ⁻¹)
  have hvrow := finiteSourceCyclicFourierVector_row K p d (ζ⁻¹) hω hcycle hstep
  have hne : v≠0 := by
    obtain ⟨x,hx⟩ := (probabilityENNWeight_finite_nonzero (fun x => ν {x}) (probabilityMeasure_atom_sum ν hν)).2
    have hxC : x∈C := by
      by_contra hn
      exact hx.ne' (periodicSupported_atom_zero C ν hs x hn)
    apply finiteSourceCyclicFourierVector_nonzero p d hd (ζ⁻¹) x
    · rw [show p 0 x=(ν {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x]
      letI := hν
      exact (ENNReal.toReal_pos hx.ne' (measure_ne_top ν {x})).ne'
    · intro r hr hrd
      rw [show p r x=(sourceKernelLawMeasure (realKernelENN K) ν r {x}).toReal from
        finiteSourceRowPower_eq_law_atom K hK hrow ν hν r x,
        finiteSourceClassZero_disjoint_successive K hK hrow hirr z ν hs x hxC r hr hrd,
        ENNReal.toReal_zero]
  have hleft : ∀ x,(∑ y,(K y x : ℂ)*v y)=ζ*v x := by
    intro x
    have hh := hvrow x
    have ht := congrArg (fun t : ℂ => ζ*t) hh
    simpa only [← mul_assoc,mul_inv_cancel₀ hζne,one_mul] using ht
  have ht := finiteSourceSpectrum_of_eigenvector (fun x y => K y x) ζ v hne hleft
  change ζ∈spectrum ℂ (finiteSourceComplexMatrix K).transpose at ht
  rwa [Matrix.spectrum_transpose] at ht

end ProSto.Markov
