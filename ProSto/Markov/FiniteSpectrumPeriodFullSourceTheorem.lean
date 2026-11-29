import ProSto.Markov.FiniteSourcePeripheralEigenvalue
import ProSto.Markov.FiniteSourceEventualPositivity
import ProSto.Markov.FiniteSourceReversibleSpectrum

/-! Full active source “Spectre et période”, ch-markov.tex:3694–3786.
The five numbered clauses concern the actual complex matrix spectrum and
actual return-time gcd. The proof follows the source: finite periodic
partition, maximum-coordinate bound, Perron residual/common phase, cyclic
Fourier sum of actual class laws, and diagonal square-root similarity. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteSpectrumPeriod_full_source_theorem (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    sourceKernelPeriod K z≤Fintype.card E ∧
    ((∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖≤1) ∧
      (∀ ζ : ℂ,ζ∈spectrum ℂ (finiteSourceComplexMatrix K) ↔
        starRingEnd ℂ ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) ∧
      (1 : ℂ)∈spectrum ℂ (finiteSourceComplexMatrix K)) ∧
    (((sourceKernelPeriod K z=1) ↔
        ∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y) ∧
      ((∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y) ↔
        ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖=1 → ζ=1)) ∧
    (∀ k : Fin (sourceKernelPeriod K z),
      finiteSourcePeriodRoot (sourceKernelPeriod K z) k.val∈spectrum ℂ (finiteSourceComplexMatrix K)) ∧
    (∀ (μ : Measure E),μ≠0 → (∀ x,μ {x}≠⊤) →
      SourceDetailedBalance (fun x => μ {x}) (realKernelENN K) →
      ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),ζ.im=0) := by
  have hab := finiteSource_aperiodic_uniform_eventual K hK hrow hirr z
  have hbc (hb : ∃ r,∀ n,r≤n → ∀ x y,0<realKernelPower K n x y) :
      ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖=1 → ζ=1 := by
    obtain ⟨r,hr⟩ := hb
    exact finiteSource_positive_power_peripheral_one K hK hrow r (hr r le_rfl)
  have hca (hc : ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖=1 → ζ=1) :
      sourceKernelPeriod K z=1 := by
    let d := sourceKernelPeriod K z
    have hd : 0<d := sourceKernelPeriod_pos K hirr z
    let ζ := finiteSourcePeriodRoot d 1
    have hp : ζ^d=1 := finiteSourcePeriodRoot_power d 1 hd
    have hs := finiteSource_roots_in_spectrum K hK hrow hirr z ζ hp
    have hu : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one hp hd.ne'
    exact (finiteSourcePeriodRoot_one_iff d hd).mp (hc ζ hs hu)
  refine ⟨sourceKernelPeriod_le_card K hK hrow hirr z,?_,?_,?_,?_⟩
  · refine ⟨finiteSourceSpectrum_norm_le_one K hK hrow,?_,finiteSourceSpectrum_one K hrow z⟩
    intro ζ
    constructor
    · exact finiteSourceSpectrum_conjugate K ζ
    · intro hh
      simpa using finiteSourceSpectrum_conjugate K (starRingEnd ℂ ζ) hh
  · exact ⟨⟨hab,fun hb => hca (hbc hb)⟩,⟨hbc,fun hc => hab (hca hc)⟩⟩
  · intro k
    exact finiteSource_roots_in_spectrum K hK hrow hirr z _
      (finiteSourcePeriodRoot_power _ k.val (sourceKernelPeriod_pos K hirr z))
  · exact finiteSource_reversible_measure_spectrum_real K hK hrow hirr

end ProSto.Markov
