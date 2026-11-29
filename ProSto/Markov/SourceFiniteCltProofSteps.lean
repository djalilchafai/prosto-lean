import ProSto.Markov.TlcFiniFullSourceTheorem

/-! Proof steps of the finite-state CLT `tlc-fini`, ch-markov.tex:3676–3685.
For the actual finite irreducible chain `S` with kernel `K`, its actual
invariant probability `μ` and every function `g` (in particular every actual
Poisson solution `L g = f - μ f`), with `M` the actual compensated process
`g(X_n)-g(X_0)-∑_{k<n}(Lg)(X_k)`:
* the oblique bracket over `n` tends a.s. to `σ²=μ(P(g²)-(Pg)²)`;
* the original Lindeberg condition of `th:tlcmart` holds for every
  deterministic normalization `σ_n → +∞` (because increments are bounded);
* `n^{-1/2} M_n → N(0,σ²)` in law, including the degenerate case `σ²=0`;
* the bounded boundary term tends to zero in probability, and the literal
  normalized sum converges to `N(0,σ²)`. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- ch-markov.tex:3676–3678. `⟨M⟩_n/n → σ²(f)` almost surely, with the
variance written as the actual invariant integral of `P(g²)-(Pg)²`. -/
theorem source_tlcFini_bracket_average (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ) :
    finiteMarkovPoissonVariance K μ g=
        ∫ x,finiteMarkovOperator K (fun y => (g y)^2) x-(finiteMarkovOperator K g x)^2 ∂μ ∧
    ∀ᵐ ω ∂S.measure,Tendsto (fun n =>
      ProSto.Martingales.obliqueBracket (sourceMarkovProcessFiltration S) S.measure
        (finiteMarkovCompensated S K g) n ω/(n : ℝ)) atTop (𝓝 (finiteMarkovPoissonVariance K μ g)) :=
  ⟨finiteMarkov_poisson_variance_integral K μ hμ g,
    finiteMarkov_bracket_strongLaw S K hK hrow htransition hirr μ hμ hInv g⟩

/-- ch-markov.tex:3678–3680. The original Lindeberg condition of the
martingale CLT holds for the actual compensated process and every
deterministic normalization tending to `+∞`, since increments are bounded. -/
theorem source_tlcFini_lindeberg (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (g : E → ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop)
    (δ : ℝ) (hδ : 0<δ) :
    letI := S.probability
    TendstoInMeasure S.measure (ProSto.Martingales.martingaleCltOriginalLindeberg S.measure
      (sourceMarkovProcessFiltration S) (finiteMarkovCompensated S K g) σ δ) atTop (0 : Ω → ℝ) := by
  letI := S.probability
  obtain ⟨B,_,hB⟩ := finiteMarkovCompensated_increment_bound S K g
  let M := finiteMarkovCompensated S K g
  let ℱ := sourceMarkovProcessFiltration S
  have hs : Tendsto (fun n => δ*σ n) atTop atTop := Filter.Tendsto.const_mul_atTop hδ hσ
  have ht : ∀ᶠ n in atTop,B≤δ*σ n := hs.eventually (eventually_ge_atTop B)
  have hz : ∀ᶠ n in atTop,ProSto.Martingales.martingaleCltOriginalLindeberg S.measure ℱ M σ δ n=0 := by
    filter_upwards [ht] with n hn
    have he (k : ℕ) : (fun ω => ProSto.Martingales.martingaleCltTailSquare
        (δ*σ n) (M (k+1) ω-M k ω))=(0 : Ω → ℝ) := by
      ext ω
      have hk : ¬ (δ*σ n < |M (k+1) ω-M k ω|) := not_lt.mpr ((hB k ω).trans hn)
      simp [ProSto.Martingales.martingaleCltTailSquare,hk]
    ext ω
    unfold ProSto.Martingales.martingaleCltOriginalLindeberg
    simp_rw [he]
    simp
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    unfold ProSto.Martingales.martingaleCltOriginalLindeberg
    have hm : StronglyMeasurable (fun ω => ∑ k ∈ Finset.range n,
        S.measure[(fun z => ProSto.Martingales.martingaleCltTailSquare (δ*σ n)
          (M (k+1) z-M k z)) | ℱ k] ω) := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k _
      exact stronglyMeasurable_condExp.mono (ℱ.le k)
    exact (hm.measurable.div_const _).aestronglyMeasurable
  · filter_upwards [] with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    exact (congrFun hn ω).symm

/-- ch-markov.tex:3680. `n^{-1/2} M_n → N(0,σ²)` in law for the actual
compensated process, in both the positive and the zero variance cases. -/
theorem source_tlcFini_martingale_clt (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ) :
    letI := S.probability
    TendstoInDistribution (fun n ω => finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
      atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  have hv := finiteMarkovPoissonVariance_nonneg K hK hrow μ g
  by_cases hzero : finiteMarkovPoissonVariance K μ g=0
  · have hM := finiteMarkov_zeroVariance_martingale S K hK hrow htransition hirr μ hμ hInv g hzero
    have hmeas (n : ℕ) : AEMeasurable
        (fun ω => finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ)) S.measure :=
      ((finiteMarkovCompensated_memLp S K g n).aestronglyMeasurable.aemeasurable).div_const _
    have hp : TendstoInMeasure S.measure
        (fun n ω => finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ)) atTop (0 : Ω → ℝ) := by
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable)
      filter_upwards [hM] with ω hω
      simp [hω]
    have hd := hp.tendstoInDistribution hmeas
    apply sourceDistribution_retarget_law S.measure S.measure
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g)))
      _ (0 : Ω → ℝ) id hd measurable_id.aemeasurable
    simp only [hzero,Real.toNNReal_zero,gaussianReal_zero_var,Measure.map_id]
    change Measure.map (fun _ : Ω => (0 : ℝ)) S.measure=Measure.dirac 0
    simp
  · have hpos := finiteMarkov_positiveVariance_compensated_clt S K hK hrow htransition hirr μ hμ hInv g
      (lt_of_le_of_ne hv (Ne.symm hzero))
    have hn := hpos.continuous_comp continuous_neg
    have hc := MeasureTheory.TendstoInDistribution.congr (Y := fun n ω =>
        finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
      (fun n => Filter.Eventually.of_forall (fun ω => by simp [neg_div]))
      Filter.EventuallyEq.rfl hn
    apply sourceDistribution_retarget_law S.measure _ _ _ _ id hc measurable_id.aemeasurable
    rw [Measure.map_id]
    change Measure.map (fun x : ℝ => -x) _=_
    rw [gaussianReal_map_neg,neg_zero]

/-- ch-markov.tex:3680–3685. The bounded boundary term tends to zero in
probability; hence `-n^{-1/2}∑(Lg)(X_{k-1})` and the literal normalized
additive functional converge in law to `N(0,σ²)`, where `Lg=f-μf`. -/
theorem source_tlcFini_boundary_and_conclusion (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f g : E → ℝ)
    (hg : finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f)) :
    letI := S.probability
    TendstoInMeasure S.measure (finiteMarkovBoundaryTerm S g) atTop (0 : Ω → ℝ) ∧
    (∀ n ω,finiteMarkovNormalizedSum S μ f n ω=
      -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ)+finiteMarkovBoundaryTerm S g n ω) ∧
    TendstoInDistribution (fun n ω => -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
      atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) ∧
    TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  have hm := source_tlcFini_martingale_clt S K hK hrow htransition hirr μ hμ hInv g
  have hn := hm.continuous_comp continuous_neg
  have hc := MeasureTheory.TendstoInDistribution.congr (Y := fun n ω =>
      -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
    (fun n => Filter.Eventually.of_forall (fun ω => by simp [neg_div]))
    Filter.EventuallyEq.rfl hn
  have hneg : TendstoInDistribution (fun n ω => -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
      atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
    apply sourceDistribution_retarget_law S.measure _ _ _ _ id hc measurable_id.aemeasurable
    rw [Measure.map_id]
    change Measure.map (fun x : ℝ => -x) _=_
    rw [gaussianReal_map_neg,neg_zero]
  exact ⟨finiteMarkovBoundaryTerm_tendsto S g,
    finiteMarkov_poisson_normalized_identity S K μ f g hg,hneg,
    finiteMarkov_clt_of_compensated S K μ f g hg hneg⟩

end ProSto.Markov
