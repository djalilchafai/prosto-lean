import ProSto.Markov.FiniteSpectrumPeriodFullSourceTheorem
import ProSto.Markov.PeriodicClassInvariantProbability
import ProSto.Markov.KolmogorovFullSourceTheorem

/-! Proof of “Spectre et période”, implication (c)⇒(a) of clause (iii)
(ch-markov.tex:3764–3774) and clause (v) (ch-markov.tex:3776–3784), step by
step, for the actual finite irreducible stochastic matrix `K`, its actual
period `d = sourceKernelPeriod K z` and actual cyclic classes
`C_i = sourcePeriodClass K hirr z i`. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3764–3765 and 3764 ((c)⇒(a)). If `1` is the only
modulus-one eigenvalue, the period cannot satisfy `d>1`; hence `d=1`. -/
theorem source_spectrum_peripheral_one_implies_aperiodic (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (hc : ∀ ζ∈spectrum ℂ (finiteSourceComplexMatrix K),‖ζ‖=1 → ζ=1) :
    ¬ 1<sourceKernelPeriod K z ∧ sourceKernelPeriod K z=1 := by
  let d := sourceKernelPeriod K z
  have hd : 0<d := sourceKernelPeriod_pos K hirr z
  let ζ := finiteSourcePeriodRoot d 1
  have hp : ζ^d=1 := finiteSourcePeriodRoot_power d 1 hd
  have hs := finiteSource_roots_in_spectrum K hK hrow hirr z ζ hp
  have hu : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one hp hd.ne'
  have h1 : d=1 := (finiteSourcePeriodRoot_one_iff d hd).mp (hc ζ hs hu)
  exact ⟨by omega,h1⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3765–3766. The classes `C_0,…,C_{d-1}` of the period
theorem are nonempty, partition `E`, and are exactly the communication
classes of `P^d` (positive-time access under `P^d` holds iff same class). -/
theorem source_period_classes_are_skeleton_classes (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    sourcePeriodSkeleton K z=countableKernelPower (realKernelENN K) (sourceKernelPeriod K z) ∧
    (∀ i,(sourcePeriodClass K hirr z i).Nonempty) ∧
    (∀ x,∃! i,x∈sourcePeriodClass K hirr z i) ∧
    (∀ x y,(∃ q : ℕ,0<q ∧ 0<countableKernelPower (sourcePeriodSkeleton K z) q x y) ↔
      ∃ i,x∈sourcePeriodClass K hirr z i ∧ y∈sourcePeriodClass K hirr z i) := by
  obtain ⟨_,_,_,hne,hpart,_⟩ := sourceKernel_periode K hK hrow hirr z
  refine ⟨sourcePeriodSkeleton_eq K hK hrow z,hne,hpart,fun x y => ?_⟩
  rw [sourcePeriodSkeleton_communicates_iff K hK hrow hirr z x y]
  constructor
  · intro h
    exact ⟨sourcePeriodIndex K hirr z x,rfl,h.symm⟩
  · rintro ⟨i,hx,hy⟩
    exact hx.trans hy.symm

/-- ch-markov.tex:3766–3768. The chain on `C_0` whose kernel is the
restriction of `P^d` to `C_0` has a unique invariant law. -/
theorem source_class_zero_skeleton_unique_law (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    let i0 : Fin (sourceKernelPeriod K z) := ⟨0,sourceKernelPeriod_pos K hirr z⟩
    (∀ x y : sourcePeriodClass K hirr z i0,
      periodicClassSkeleton K hirr z i0 x y=ENNReal.ofReal (realKernelPower K (sourceKernelPeriod K z) x y)) ∧
    ∃! π : sourcePeriodClass K hirr z i0 → ℝ≥0∞,
      InvariantENNWeight (periodicClassSkeleton K hirr z i0) π ∧ (∑' y,π y)=1 := by
  intro i0
  refine ⟨fun x y => rfl,?_⟩
  have hirrC : ∀ u v : sourcePeriodClass K hirr z i0,∃ n : ℕ,0<n ∧
      0<countableKernelPower (periodicClassSkeleton K hirr z i0) n u v := by
    intro u v
    obtain ⟨r,hr⟩ := periodicClassSkeleton_eventual K hK hrow hirr z i0 u v
    exact ⟨r+1,Nat.succ_pos r,hr (r+1) (Nat.le_succ r)⟩
  obtain ⟨u,hu⟩ := (sourceKernel_periode K hK hrow hirr z).2.2.2.1 i0
  exact (finite_irreducible_positiveRecurrent _ (periodicClassSkeleton_rows K hK hrow hirr z i0)
    hirrC ⟨u,hu⟩).2.2

/-- ch-markov.tex:3768–3769. If `μ` is a law carried by `C_0`, then
`μP^r` is carried by `C_r` (the class of index `r mod d`) for every `r`. -/
theorem source_class_zero_law_carried_by_class (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (ν : Measure E)
    (hs : ν (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0)
    (r : ℕ) (y : E) (hy : (sourcePeriodIndex K hirr z y).val≠r%sourceKernelPeriod K z) :
    sourceKernelLawMeasure (realKernelENN K) ν r {y}=0 := by
  obtain ⟨bounds,sums⟩ := realKernelPower_bounds_and_convolution_summable K hK hrow
  rw [sourceKernelLawMeasure_singleton]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : x∈sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩
  · have hzero : realKernelPower K r x y≤0 := by
      by_contra hpos
      have h := sourcePeriodIndex_power K hK hrow hirr z (lt_of_not_ge hpos)
      change sourcePeriodIndex K hirr z x=_ at hx
      rw [hx] at h
      simp only [zero_add] at h
      exact hy h
    rw [← ofReal_realKernelPower_eq_countableKernelPower K hK sums,ENNReal.ofReal_of_nonpos hzero,mul_zero]
  · rw [periodicSupported_atom_zero _ ν hs x hx,zero_mul]

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem source_period_root_inverse (d : ℕ) :
    (finiteSourcePeriodRoot d 1)⁻¹=Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ))) := by
  rw [finiteSourcePeriodRoot,← Complex.exp_neg]
  simp

/-- ch-markov.tex:3769–3774. For a `P^d`-invariant probability `μ` carried
by `C_0` (e.g. the unique invariant law of the restricted chain), the row
vector `ν = ∑_{r<d} e^{2πir/d} μP^r` is nonzero and satisfies
`νP = e^{-2πi/d} ν`; if `d>1`, `e^{-2πi/d}` is an eigenvalue of modulus one
different from `1`, contradicting (c). -/
theorem source_cyclic_fourier_eigenvector (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hs : μ (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0)
    (hinv : sourceKernelLawMeasure (realKernelENN K) μ (sourceKernelPeriod K z)=μ) :
    let d := sourceKernelPeriod K z
    let ν := finiteSourceCyclicFourierVector
      (fun r x => (sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal) d (finiteSourcePeriodRoot d 1)
    ν≠0 ∧ (∀ x,(∑ y,(K y x : ℂ)*ν y)=Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ)))*ν x) ∧
    (1<d → Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ)))∈spectrum ℂ (finiteSourceComplexMatrix K) ∧
      ‖Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ)))‖=1 ∧
      Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ)))≠1) := by
  intro d ν
  have hd : 0<d := sourceKernelPeriod_pos K hirr z
  let C := sourcePeriodClass K hirr z ⟨0,hd⟩
  let p := finiteSourceRowPower K (fun x => (μ {x}).toReal)
  have hpe : (fun r x => (sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal)=p := by
    ext r x
    exact (finiteSourceRowPower_eq_law_atom K hK hrow μ hμ r x).symm
  have hν : ν=finiteSourceCyclicFourierVector p d (finiteSourcePeriodRoot d 1) := by
    dsimp only [ν]; rw [hpe]
  have hcycle : p d=p 0 := by
    ext x
    rw [show p 0 x=(μ {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x,
      show p d x=(sourceKernelLawMeasure (realKernelENN K) μ d {x}).toReal from
        finiteSourceRowPower_eq_law_atom K hK hrow μ hμ d x,hinv]
  have hstep : ∀ r x,(∑ y,K y x*p r y)=p (r+1) x := finiteSourceRowPower_succ K _
  let ω := finiteSourcePeriodRoot d 1
  have hω : ω^d=1 := finiteSourcePeriodRoot_power d 1 hd
  have hω0 : ω≠0 := by intro he; rw [he,zero_pow hd.ne'] at hω; exact zero_ne_one hω
  have hvrow := finiteSourceCyclicFourierVector_row K p d ω hω hcycle hstep
  have hne : ν≠0 := by
    rw [hν]
    obtain ⟨x,hx⟩ := (probabilityENNWeight_finite_nonzero (fun x => μ {x}) (probabilityMeasure_atom_sum μ hμ)).2
    have hxC : x∈C := by
      by_contra hn
      exact hx.ne' (periodicSupported_atom_zero C μ hs x hn)
    apply finiteSourceCyclicFourierVector_nonzero p d hd ω x
    · rw [show p 0 x=(μ {x}).toReal from congrFun (finiteSourceRowPower_zero K _) x]
      exact (ENNReal.toReal_pos hx.ne' (measure_ne_top μ {x})).ne'
    · intro r hr hrd
      rw [show p r x=(sourceKernelLawMeasure (realKernelENN K) μ r {x}).toReal from
        finiteSourceRowPower_eq_law_atom K hK hrow μ hμ r x,
        finiteSourceClassZero_disjoint_successive K hK hrow hirr z μ hs x hxC r hr hrd,
        ENNReal.toReal_zero]
  have hleft : ∀ x,(∑ y,(K y x : ℂ)*ν y)=Complex.exp (-(2*Real.pi*Complex.I/(d : ℂ)))*ν x := by
    intro x
    rw [← source_period_root_inverse d,hν]
    have hh := congrArg (fun t : ℂ => ω⁻¹*t) (hvrow x)
    simpa only [← mul_assoc,inv_mul_cancel₀ hω0,one_mul] using hh
  refine ⟨hne,hleft,fun hd1 => ⟨?_,?_,?_⟩⟩
  · have ht := finiteSourceSpectrum_of_eigenvector (fun x y => K y x) _ ν hne hleft
    change _∈spectrum ℂ (finiteSourceComplexMatrix K).transpose at ht
    rwa [Matrix.spectrum_transpose] at ht
  · rw [← source_period_root_inverse d,norm_inv,Complex.norm_eq_one_of_pow_eq_one hω hd.ne',inv_one]
  · rw [← source_period_root_inverse d]
    intro h
    have : ω=1 := by rw [← inv_inv ω,h,inv_one]
    exact absurd ((finiteSourcePeriodRoot_one_iff d hd).mp this) (by omega)

/-- Non-vacuity of the hypotheses of `source_cyclic_fourier_eigenvector`
(ch-markov.tex:3766–3769): the normalized restriction to `C_0` of the actual
invariant law of `P` is a probability carried by `C_0` and invariant under
`P^d`, i.e. (lifted to `E`) an invariant law of the restricted chain. -/
theorem source_class_zero_invariant_law_exists (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    ∃ μ : Measure E,IsProbabilityMeasure μ ∧
      μ (sourcePeriodClass K hirr z ⟨0,sourceKernelPeriod_pos K hirr z⟩)ᶜ=0 ∧
      sourceKernelLawMeasure (realKernelENN K) μ (sourceKernelPeriod K z)=μ := by
  have hi := finiteSource_real_irreducible_enn K hK hrow hirr
  obtain ⟨π,⟨hπ,hπs⟩,_⟩ := (finite_irreducible_positiveRecurrent _ (sourcePeriodENN_rows K hK hrow) hi z).2.2
  let μ0 := sourceReversibleWeightMeasure π
  have hμs (x : E) : μ0 {x}=π x := sourceReversibleWeightMeasure_singleton π x
  have hμp : IsProbabilityMeasure μ0 := by
    constructor
    show sourceReversibleWeightMeasure π Set.univ=1
    rw [sourceReversibleWeightMeasure,Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact hπs
  have hInv : InvariantENNWeight (realKernelENN K) (fun x => μ0 {x}) := by simpa only [hμs] using hπ
  let i0 : Fin (sourceKernelPeriod K z) := ⟨0,sourceKernelPeriod_pos K hirr z⟩
  exact ⟨periodicClassLimitMeasure (sourcePeriodClass K hirr z i0) μ0,
    periodicClassLimitMeasure_probability _ μ0 hμp (periodicClass_positive_mass K hK hrow hirr z i0 μ0 hμp hInv),
    finiteSourceClassLimit_supported _ μ0,
    finiteSourceClassLimit_skeleton_invariant K hK hrow hirr z i0 μ0 hInv⟩

/-- ch-markov.tex:3776–3778. For `P` irreducible on `E` finite there is a
unique invariant law, and it charges every state. -/
theorem source_finite_irreducible_unique_positive_law (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    (∃! π : E → ℝ≥0∞,InvariantENNWeight (realKernelENN K) π ∧ (∑' y,π y)=1) ∧
    ∀ π : E → ℝ≥0∞,InvariantENNWeight (realKernelENN K) π → (∑' y,π y)=1 → ∀ x,0<π x := by
  have hi := finiteSource_real_irreducible_enn K hK hrow hirr
  refine ⟨(finite_irreducible_positiveRecurrent _ (sourcePeriodENN_rows K hK hrow) hi z).2.2,?_⟩
  intro π hπ hsum x
  apply invariantENNWeight_pos_of_irreducible _ _ hπ _ hi x
  by_contra! h
  have : (∑' y,π y)=0 := ENNReal.tsum_eq_zero.mpr (fun y => nonpos_iff_eq_zero.mp (h y))
  rw [hsum] at this
  exact one_ne_zero this

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3778–3779. With positive weights, `D = diag(μ)` is
invertible. -/
theorem source_diagonal_invertible (p : E → ℝ) (hp : ∀ x,0<p x) :
    IsUnit (Matrix.diagonal p) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun x _ => (hp x).ne'))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3779–3781. Reversibility of the positive weights gives
`S = √D P √(D⁻¹) = √(D⁻¹) Pᵀ √D`, whose entries are
`√p(x) P(x,y)/√p(y)`. -/
theorem source_reversible_symmetrization_identity (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) (hb : ∀ x y,p x*K x y=p y*K y x) :
    Matrix.diagonal (fun x => Real.sqrt (p x))*(Matrix.of K)*
        Matrix.diagonal (fun x => (Real.sqrt (p x))⁻¹)=
      (fun x y => finiteSourceSymmetrizedKernel K p x y) ∧
    Matrix.diagonal (fun x => (Real.sqrt (p x))⁻¹)*(Matrix.of K).transpose*
        Matrix.diagonal (fun x => Real.sqrt (p x))=
      (fun x y => finiteSourceSymmetrizedKernel K p x y) := by
  have hsymm := finiteSourceSymmetrizedKernel_symmetric K p hp hb
  constructor
  · ext x y
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,finiteSourceSymmetrizedKernel,div_eq_mul_inv]
  · ext x y
    rw [hsymm x y]
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,finiteSourceSymmetrizedKernel,div_eq_mul_inv]
    ring

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3782–3783. `P` and `S` are similar (conjugate by the
invertible diagonal `√D`) and therefore have the same spectrum. -/
theorem source_reversible_similar_same_spectrum (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) :
    Matrix.diagonal (fun x => Real.sqrt (p x))*Matrix.diagonal (fun x => (Real.sqrt (p x))⁻¹)=1 ∧
    Matrix.diagonal (fun x => (Real.sqrt (p x))⁻¹)*Matrix.diagonal (fun x => Real.sqrt (p x))=1 ∧
    Matrix.diagonal (fun x => Real.sqrt (p x))*(Matrix.of K)*
        Matrix.diagonal (fun x => (Real.sqrt (p x))⁻¹)=
      (fun x y => finiteSourceSymmetrizedKernel K p x y) ∧
    spectrum ℂ (finiteSourceComplexMatrix (finiteSourceSymmetrizedKernel K p))=
      spectrum ℂ (finiteSourceComplexMatrix K) := by
  have hn (x : E) : Real.sqrt (p x)≠0 := (Real.sqrt_pos.mpr (hp x)).ne'
  refine ⟨?_,?_,?_,finiteSourceSymmetrizedKernel_spectrum K p hp⟩
  · rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hn _)]
    exact Matrix.diagonal_one
  · rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hn _)]
    exact Matrix.diagonal_one
  · ext x y
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,finiteSourceSymmetrizedKernel,div_eq_mul_inv]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3783–3784. A real symmetric matrix has a real spectrum. -/
theorem source_real_symmetric_spectrum_real (L : E → E → ℝ)
    (hsymm : ∀ x y,L x y=L y x) (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix L)) :
    ζ.im=0 := by
  have hherm : (finiteSourceComplexMatrix L).IsHermitian := by
    ext x y
    simp [finiteSourceComplexMatrix,Matrix.conjTranspose_apply,hsymm y x]
  rw [hherm.spectrum_eq_image_range] at hζ
  rcases hζ with ⟨t,_,rfl⟩
  rfl

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3783–3784 applied: the symmetrized `S` of a reversible
positive weight is real symmetric, so `P` has a real spectrum. -/
theorem source_reversible_spectrum_real_via_symmetrization (K : E → E → ℝ) (p : E → ℝ)
    (hp : ∀ x,0<p x) (hb : ∀ x y,p x*K x y=p y*K y x)
    (ζ : ℂ) (hζ : ζ∈spectrum ℂ (finiteSourceComplexMatrix K)) : ζ.im=0 := by
  rw [← finiteSourceSymmetrizedKernel_spectrum K p hp] at hζ
  exact source_real_symmetric_spectrum_real _ (finiteSourceSymmetrizedKernel_symmetric K p hp hb) ζ hζ

end ProSto.Markov
