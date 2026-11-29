import ProSto.Markov.SourceSpectrumCyclicReversibleProofSteps

/-! Census exhaustiveness audit, batch `cx-markov-b`, `ch-markov.tex` (source v2) l. 3821,
proof of clause (iv) of “Spectre et période”: « L'argument de la preuve du (iii) permet de
conclure. »

The argument of (iii) (`source_cyclic_fourier_eigenvector`, l. 3810–3820) takes an invariant law
`μ` of the restricted chain `P^d` on `C_0`, forms `ν = ∑_{r<d} ω^r μP^r` with `ω = e^{2πi/d}`,
and obtains `ν ≠ 0`, `νP = ω⁻¹ ν`. Here the same argument is run with an arbitrary `d`-th root
of unity `ω` (in particular `ω = e^{2πik/d}`, `0 ≤ k ≤ d-1`): `ν ≠ 0`, `νP = ω⁻¹ ν`, hence
`ω⁻¹` and (running it with `ω⁻¹`) `ω` belong to the spectrum. Same objects as the accepted
endpoints: the actual real kernel `K`, its actual period `sourceKernelPeriod K z`, its actual
cyclic classes `sourcePeriodClass`, the actual laws `μP^r = sourceKernelLawMeasure`. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- ch-markov.tex (v2) l. 3821: the cyclic Fourier argument of the proof of (iii), run with an
arbitrary `d`-th root of unity `ω`. For a law `μ` carried by `C_0` and invariant by `P^d`, the
row vector `ν = ∑_{r<d} ω^r μP^r` is nonzero, `νP = ω⁻¹ ν`, and both `ω⁻¹` and `ω` are
eigenvalues of `P`. -/
theorem census_cyclic_fourier_argument_any_root (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hs : μ (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0)
    (hinv : sourceKernelLawMeasure (realKernelENN K) μ (sourceKernelPeriod K z)=μ)
    (ω : ℂ) (hω : ω^(sourceKernelPeriod K z)=1) :
    let d := sourceKernelPeriod K z
    let ν := finiteSourceCyclicFourierVector
      (fun r x => (sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal) d ω
    ν≠0 ∧ (∀ x,(∑ y,(K y x : ℂ)*ν y)=ω⁻¹*ν x) ∧
      ω⁻¹∈spectrum ℂ (finiteSourceComplexMatrix K) ∧
      ω∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  intro d ν
  have hd : 0<d := sourceKernelPeriod_pos K hirr z
  let C := sourcePeriodClass K hirr z ⟨0,hd⟩
  let p := finiteSourceRowPower K (fun x => (μ {x}).toReal)
  have hpe : (fun r x => (sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal)=p := by
    ext r x
    exact (finiteSourceRowPower_eq_law_atom K hK hrow μ hμ r x).symm
  have hcycle : p d=p 0 := by
    ext x
    rw [show p 0 x=(μ {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x,
      show p d x=(sourceKernelLawMeasure (realKernelENN K) μ d {x}).toReal from
        finiteSourceRowPower_eq_law_atom K hK hrow μ hμ d x,hinv]
  have hstep : ∀ r x,(∑ y,K y x*p r y)=p (r+1) x := finiteSourceRowPower_succ K _
  -- the Fourier vector for any `d`-th root `η` is a nonzero left eigenvector for `η⁻¹`
  have key : ∀ η : ℂ, η^d=1 →
      finiteSourceCyclicFourierVector p d η≠0 ∧
      ∀ x,(∑ y,(K y x : ℂ)*finiteSourceCyclicFourierVector p d η y)=
        η⁻¹*finiteSourceCyclicFourierVector p d η x := by
    intro η hη
    have hη0 : η≠0 := by intro he; rw [he,zero_pow hd.ne'] at hη; exact zero_ne_one hη
    have hvrow := finiteSourceCyclicFourierVector_row K p d η hη hcycle hstep
    refine ⟨?_,fun x => ?_⟩
    · obtain ⟨x,hx⟩ :=
        (probabilityENNWeight_finite_nonzero (fun x => μ {x}) (probabilityMeasure_atom_sum μ hμ)).2
      have hxC : x∈C := by
        by_contra hn
        exact hx.ne' (periodicSupported_atom_zero C μ hs x hn)
      apply finiteSourceCyclicFourierVector_nonzero p d hd η x
      · rw [show p 0 x=(μ {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x]
        exact (ENNReal.toReal_pos hx.ne' (measure_ne_top μ {x})).ne'
      · intro r hr hrd
        rw [show p r x=(sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal from
          finiteSourceRowPower_eq_law_atom K hK hrow μ hμ r x,
          finiteSourceClassZero_disjoint_successive K hK hrow hirr z μ hs x hxC r hr hrd,
          ENNReal.toReal_zero]
    · have hh := congrArg (fun t : ℂ => η⁻¹*t) (hvrow x)
      simpa only [← mul_assoc,inv_mul_cancel₀ hη0,one_mul] using hh
  have spec : ∀ η : ℂ, η^d=1 → η⁻¹∈spectrum ℂ (finiteSourceComplexMatrix K) := by
    intro η hη
    obtain ⟨hne,hleft⟩ := key η hη
    have ht := finiteSourceSpectrum_of_eigenvector (fun x y => K y x) _ _ hne hleft
    change _∈spectrum ℂ (finiteSourceComplexMatrix K).transpose at ht
    rwa [Matrix.spectrum_transpose] at ht
  have hν : ν=finiteSourceCyclicFourierVector p d ω := by
    dsimp only [ν]; rw [hpe]
  obtain ⟨hne,hleft⟩ := key ω hω
  refine ⟨hν ▸ hne,hν ▸ hleft,spec ω hω,?_⟩
  have h' : (ω⁻¹)^d=1 := by rw [inv_pow,hω,inv_one]
  simpa using spec ω⁻¹ h'

/-- ch-markov.tex (v2) l. 3712–3713 and 3821: clause (iv) by the argument of (iii). With the
invariant law of the restricted chain on `C_0` (accepted `source_class_zero_invariant_law_exists`),
for every `0 ≤ k ≤ d-1` the cyclic Fourier vector with `ω = e^{2πik/d}` is a nonzero left
eigenvector, and `e^{2πik/d}` lies in the spectrum of `P`. -/
theorem census_period_roots_in_spectrum_by_iii_argument (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    ∃ μ : Measure E,IsProbabilityMeasure μ ∧
      μ (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0 ∧
      sourceKernelLawMeasure (realKernelENN K) μ (sourceKernelPeriod K z)=μ ∧
      ∀ k : Fin (sourceKernelPeriod K z),
        let ω := finiteSourcePeriodRoot (sourceKernelPeriod K z) k.val
        let ν := finiteSourceCyclicFourierVector
          (fun r x => (sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal)
          (sourceKernelPeriod K z) ω
        ν≠0 ∧ (∀ x,(∑ y,(K y x : ℂ)*ν y)=ω⁻¹*ν x) ∧
          ω∈spectrum ℂ (finiteSourceComplexMatrix K) := by
  obtain ⟨μ,hμ,hs,hinv⟩ := source_class_zero_invariant_law_exists K hK hrow hirr z
  refine ⟨μ,hμ,hs,hinv,fun k => ?_⟩
  have hω := finiteSourcePeriodRoot_power (sourceKernelPeriod K z) k.val
    (sourceKernelPeriod_pos K hirr z)
  obtain ⟨h1,h2,_,h4⟩ := census_cyclic_fourier_argument_any_root K hK hrow hirr z μ hμ hs hinv _ hω
  exact ⟨h1,h2,h4⟩

end ProSto.Markov
