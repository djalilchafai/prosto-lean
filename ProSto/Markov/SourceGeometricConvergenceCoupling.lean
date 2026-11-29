import ProSto.Markov.CvAperExpFiniFullSourceTheorem
import ProSto.Markov.IndependentProductSourceProcess
import ProSto.Markov.KolmogorovFullSourceTheorem
import ProSto.Markov.FiniteSourceRootsSpectrum

/-! Theorem `cv-aper-exp-fini` (ch-markov.tex:3790–3798) and the opening
steps of its proof (ch-markov.tex:3809–3813, 3850–3853).
* The invariant law of a finite irreducible aperiodic kernel exists and is
  unique, so the theorem's bound is not vacuous; the bound itself is the
  accepted endpoint `cv_aper_exp_fini_full_source_theorem`.
* Doblin: `ε = min_{x,y} P^r(x,y) > 0` for some `r ≥ 1`, and
  `P^r(x,y) ≥ ε ≥ ε μ(y)` for every probability `μ`.
* Coupling: for any two independent chains `X`, `Y` on a common probability
  space, with kernel `P^r` and initial laws `δ_x` and `μ`, the pair
  `Z=(X,Y)` has initial law `δ_x ⊗ μ` and satisfies the Markov property with
  kernel `C((x,y),(x',y')) = P^r(x,x')P^r(y,y')`. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- ch-markov.tex:3791–3792. A finite irreducible kernel has exactly one
invariant probability law `μ`. -/
theorem source_cvAperExp_invariant_law_exists_unique (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) :
    ∃! μ : Measure E,IsProbabilityMeasure μ ∧ InvariantENNWeight (realKernelENN K) (fun x => μ {x}) := by
  have hi := finiteSource_real_irreducible_enn K hK hrow hirr
  obtain ⟨π,⟨hπ,hπs⟩,hu⟩ := (finite_irreducible_positiveRecurrent _ (sourcePeriodENN_rows K hK hrow) hi z).2.2
  let μ := sourceReversibleWeightMeasure π
  have hμs (x : E) : μ {x}=π x := sourceReversibleWeightMeasure_singleton π x
  have hμp : IsProbabilityMeasure μ := by
    constructor
    show sourceReversibleWeightMeasure π Set.univ=1
    rw [sourceReversibleWeightMeasure,Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact hπs
  refine ⟨μ,⟨hμp,by simpa only [hμs] using hπ⟩,?_⟩
  rintro μ' ⟨hμ',hInv'⟩
  have he := hu (fun x => μ' {x}) ⟨hInv',probabilityMeasure_atom_sum μ' hμ'⟩
  apply Measure.ext_of_singleton
  intro x
  rw [hμs]
  exact congrFun he x

/-- ch-markov.tex:3793–3798. For `P` finite irreducible aperiodic, there are
`0<ρ<1` and `r>0` depending only on `P` such that, for the (unique)
invariant law `μ`, `max_x ‖Pⁿ(x,·)-μ‖_VT ≤ ρ^{⌊n/r⌋} → 0`. -/
theorem source_cvAperExp_statement (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r : ℕ,0<r ∧ ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      Tendsto (fun n : ℕ => ρ^(n/r)) atTop (𝓝 0) ∧
      (∃! μ : Measure E,IsProbabilityMeasure μ ∧ InvariantENNWeight (realKernelENN K) (fun x => μ {x})) ∧
      ∀ (μ : Measure E),IsProbabilityMeasure μ →
        InvariantENNWeight (realKernelENN K) (fun x => μ {x}) →
        (∀ n,finiteKernelWorstRowTotalVariation K μ z n≤ρ^(n/r)) ∧
        Tendsto (finiteKernelWorstRowTotalVariation K μ z) atTop (𝓝 0) := by
  obtain ⟨r,hr,ρ,hρ0,hρ1,ht,h⟩ := cv_aper_exp_fini_full_source_theorem K hK hrow hirr z haper
  exact ⟨r,hr,ρ,hρ0,hρ1,ht,source_cvAperExp_invariant_law_exists_unique K hK hrow hirr z,
    fun μ hμ hInv => ⟨(h μ hμ hInv).2.1,(h μ hμ hInv).2.2⟩⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- ch-markov.tex:3809–3810. There is `r ≥ 1` with
`ε = min_{x,y} P^r(x,y) > 0` (the minimum is attained). -/
theorem source_cvAperExp_positive_block (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r : ℕ,1≤r ∧ ∃ ε : ℝ,0<ε ∧ (∀ x y,ε≤realKernelPower K r x y) ∧
      ∃ x y,realKernelPower K r x y=ε := by
  obtain ⟨r,hr,ε,hε,_,hmin,x,y,hxy⟩ := finiteSource_positive_block_minimum K hK hrow hirr z haper
  exact ⟨r,hr,ε,hε,hmin,x,y,hxy.symm⟩

omit [MeasurableSingletonClass E] in
/-- ch-markov.tex:3810–3813. Doblin condition: with `r` and `ε` as above,
`P^r(x,y) ≥ ε ≥ ε μ(y)` for all `x,y` and every probability law `μ`
(in particular the invariant law). -/
theorem source_cvAperExp_doblin_condition (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1) :
    ∃ r : ℕ,1≤r ∧ ∃ ε : ℝ,0<ε ∧ (∃ x y,realKernelPower K r x y=ε) ∧
      ∀ μ : Measure E,IsProbabilityMeasure μ → ∀ x y,
        ε≤realKernelPower K r x y ∧ ε*(μ {y}).toReal≤ε := by
  obtain ⟨r,hr,ε,hε,hmin,hatt⟩ := source_cvAperExp_positive_block K hK hrow hirr z haper
  refine ⟨r,hr,ε,hε,hatt,fun μ hμ x y => ⟨hmin x y,?_⟩⟩
  have h1 : (μ {y}).toReal≤1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {y}))
    simpa using this
  nlinarith

omit [Fintype E] in
/-- ch-markov.tex:3850–3853. Two independent chains `X`, `Y` on a common
probability space, both with kernel `P^r`, `X₀ ~ δ_x`, `Y₀ ~ μ`: the pair
`Z=(X,Y)` has initial law `δ_x ⊗ μ` and satisfies the Markov property with
kernel `C((x,y),(x',y'))=P^r(x,x')P^r(y,y')` (in joint form, including null
histories, and in conditional form). -/
theorem source_cvAperExp_independent_coupling_markov
    {Ω : Type*} [MeasurableSpace Ω] [Countable E]
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1) (r : ℕ)
    (S R : SourceMarkovProcess Ω E) (hmeas : R.measure=S.measure)
    (hindep : IndepFun S.trajectory R.trajectory S.measure)
    (hS : S.transition=countableKernelPower (realKernelENN K) r)
    (hR : R.transition=countableKernelPower (realKernelENN K) r)
    (x : E) (hSinit : S.initialLaw=fun y => if y=x then 1 else 0)
    (μ : Measure E) (hRinit : R.initialLaw=fun y => μ {y}) :
    let Z : Ω → ℕ → E×E := fun ω n => (S.trajectory ω n,R.trajectory ω n)
    let C : E×E → E×E → ℝ≥0∞ := independentProductKernel (countableKernelPower (realKernelENN K) r)
    (∀ a b : E×E,C a b=ENNReal.ofReal (realKernelPower K r a.1 b.1*realKernelPower K r a.2 b.2)) ∧
    (∀ a : E×E,S.measure {ω | Z ω 0=a}=(if a.1=x then 1 else 0)*μ {a.2}) ∧
    (∀ (n : ℕ) (a : Fin (n+1) → E×E) (b : E×E),
      S.measure {ω | (∀ i : Fin (n+1),Z ω i.val=a i) ∧ Z ω (n+1)=b}=
        C (a (Fin.last n)) b*S.measure {ω | ∀ i : Fin (n+1),Z ω i.val=a i}) ∧
    (∀ (n : ℕ) (a : Fin (n+1) → E×E) (b : E×E),
      S.measure {ω | ∀ i : Fin (n+1),Z ω i.val=a i}≠0 →
      S.measure {ω | (∀ i : Fin (n+1),Z ω i.val=a i) ∧ Z ω (n+1)=b}/
        S.measure {ω | ∀ i : Fin (n+1),Z ω i.val=a i}=C (a (Fin.last n)) b) := by
  intro Z C
  let := S.probability
  obtain ⟨bounds,sums⟩ := realKernelPower_bounds_and_convolution_summable K hK hrow
  have hC (a b : E×E) : C a b=ENNReal.ofReal (realKernelPower K r a.1 b.1*realKernelPower K r a.2 b.2) := by
    simp only [C,independentProductKernel]
    rw [ENNReal.ofReal_mul (bounds r _ _).1,ofReal_realKernelPower_eq_countableKernelPower K hK sums,
      ofReal_realKernelPower_eq_countableKernelPower K hK sums]
  have hhist (n : ℕ) (c : Fin (n+1) → E) : MeasurableSet {p : ℕ → E | ∀ i : Fin (n+1),p i.val=c i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
  have hnext (n : ℕ) (c : Fin (n+1) → E) (e : E) :
      MeasurableSet {p : ℕ → E | (∀ i : Fin (n+1),p i.val=c i) ∧ p (n+1)=e} :=
    (hhist n c).inter (measurable_pi_apply _ (measurableSet_singleton _))
  have hzero (e : E) : MeasurableSet {p : ℕ → E | p 0=e} := measurable_pi_apply _ (measurableSet_singleton _)
  have hindep' := hindep.measure_inter_preimage_eq_mul
  have hjoint (n : ℕ) (a : Fin (n+1) → E×E) :
      S.measure {ω | ∀ i : Fin (n+1),Z ω i.val=a i}=
        S.measure {ω | ∀ i : Fin (n+1),S.trajectory ω i.val=(a i).1}*
          R.measure {ω | ∀ i : Fin (n+1),R.trajectory ω i.val=(a i).2} := by
    have he : {ω | ∀ i : Fin (n+1),Z ω i.val=a i}=
        S.trajectory⁻¹' {p | ∀ i : Fin (n+1),p i.val=(a i).1} ∩
          R.trajectory⁻¹' {p | ∀ i : Fin (n+1),p i.val=(a i).2} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Z,Prod.ext_iff,forall_and]
    rw [he,hindep' _ _ (hhist n _) (hhist n _),hmeas]
    rfl
  have hjoint' (n : ℕ) (a : Fin (n+1) → E×E) (b : E×E) :
      S.measure {ω | (∀ i : Fin (n+1),Z ω i.val=a i) ∧ Z ω (n+1)=b}=
        C (a (Fin.last n)) b*S.measure {ω | ∀ i : Fin (n+1),Z ω i.val=a i} := by
    have he : {ω | (∀ i : Fin (n+1),Z ω i.val=a i) ∧ Z ω (n+1)=b}=
        S.trajectory⁻¹' {p | (∀ i : Fin (n+1),p i.val=(a i).1) ∧ p (n+1)=b.1} ∩
          R.trajectory⁻¹' {p | (∀ i : Fin (n+1),p i.val=(a i).2) ∧ p (n+1)=b.2} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Z,Prod.ext_iff,forall_and]
      tauto
    rw [he,hindep' _ _ (hnext n _ _) (hnext n _ _),hjoint n a]
    have h1 := sourceMarkovProcess_history_next_joint S n (fun i => (a i).1) b.1
    have h2 := sourceMarkovProcess_history_next_joint R n (fun i => (a i).2) b.2
    rw [hmeas] at h2
    change S.measure {ω | (∀ i : Fin (n+1),S.trajectory ω i.val=(a i).1) ∧ S.trajectory ω (n+1)=b.1}*
      S.measure {ω | (∀ i : Fin (n+1),R.trajectory ω i.val=(a i).2) ∧ R.trajectory ω (n+1)=b.2}=_
    rw [h1,h2,hmeas,hS,hR]
    simp only [C,independentProductKernel]
    ring
  refine ⟨hC,?_,hjoint',?_⟩
  · intro a
    have he : {ω | Z ω 0=a}=S.trajectory⁻¹' {p | p 0=a.1} ∩ R.trajectory⁻¹' {p | p 0=a.2} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Z,Prod.ext_iff]
    rw [he,hindep' _ _ (hzero _) (hzero _)]
    change S.measure {ω | S.trajectory ω 0=a.1}*S.measure {ω | R.trajectory ω 0=a.2}=_
    rw [S.initial_atom,← hmeas,R.initial_atom,hSinit,hRinit]
  · intro n a b hpos
    rw [hjoint' n a b,ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]

end ProSto.Markov
