import ProSto.Markov.FiniteSourceReversibleSimilarity
import ProSto.Markov.FiniteSourceRootsSpectrum
import ProSto.Markov.ReversibilitySourceRowMeasure

/-! Original finite source measure conventions, without a supplied positive
weight or symmetric-similarity contract. Positivity follows from irreducibility. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finiteSource_reversible_measure_spectrum_real (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hne : μ≠0) (hfinite : ∀ x,μ {x}≠⊤)
    (hb : SourceDetailedBalance (fun x => μ {x}) (realKernelENN K))
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) : ζ.im=0 := by
  have hi : InvariantENNWeight (realKernelENN K) (fun x => μ {x}) := by
    intro y
    simpa only [mul_comm] using sourceDetailedBalance_measure_invariant μ (realKernelENN K)
      (sourcePeriodENN_rows K hK hrow) hb y
  have hp (x : E) : 0<μ {x} := invariantENNWeight_pos_of_irreducible _ _ hi
    (sourceMeasure_has_positive_atom μ hne) (finiteSource_real_irreducible_enn K hK hrow hirr) x
  have hpr (x : E) : 0<(μ {x}).toReal := ENNReal.toReal_pos (hp x).ne' (hfinite x)
  have hbr (x y : E) : (μ {x}).toReal*K x y=(μ {y}).toReal*K y x := by
    have hh := congrArg ENNReal.toReal (hb x y)
    simpa only [ENNReal.toReal_mul,realKernelENN,ENNReal.toReal_ofReal (hK _ _)] using hh
  exact finiteSource_reversible_positive_spectrum_real K (fun x => (μ {x}).toReal) hpr hbr ζ hζ

end ProSto.Markov
