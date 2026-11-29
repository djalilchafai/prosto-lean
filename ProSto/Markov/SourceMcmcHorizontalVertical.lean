import ProSto.Markov.SourceLongTimeReplicaSampling
import ProSto.Markov.RecurrentInvariantTimeStrongLaws
import Mathlib.Probability.StrongLaw

/-! MCMC, `ch-markov.tex` lines 3179–3185: the horizontal (ergodic time
average) and vertical (independent sample of the time-`n` law, `n` large)
approximations of `E f(X) = ∫ f dμ` for an irreducible chain of invariant
law `μ`, on the original probability space. -/
open Filter MeasureTheory ProbabilityTheory ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
universe u
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

omit [DecidableEq E] in
/-- An i.i.d. sample (pairwise independence suffices) of a probability law
`ℓ` on `E`: empirical means of a bounded test converge a.s. to `∫ f dℓ`. -/
theorem source_iid_sample_mean_tendsto {Ω' : Type u} [MeasurableSpace Ω']
    (P : Measure Ω') [IsProbabilityMeasure P] (ℓ : Measure E)
    (Z : ℕ → Ω' → E) (meas : ∀ i, Measurable (Z i)) (law : ∀ i, P.map (Z i) = ℓ)
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) P)
    (f : E → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ => (∑ i ∈ Finset.range r, f (Z i ω)) / r) atTop
      (𝓝 (∫ x, f x ∂ℓ)) := by
  have fm : Measurable f := measurable_of_countable f
  have hℓ : IsProbabilityMeasure ℓ := by
    rw [← law 0]; exact (Measure.isProbabilityMeasure_map_iff (meas 0).aemeasurable).mpr inferInstance
  have intf : Integrable f ℓ :=
    Integrable.of_bound fm.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  let X : ℕ → Ω' → ℝ := fun i ω => f (Z i ω)
  have hint : Integrable (X 0) P := by
    have : Integrable f (P.map (Z 0)) := by rw [law 0]; exact intf
    exact this.comp_measurable (meas 0)
  have hindep : Pairwise fun i j => IndepFun (X i) (X j) P :=
    fun i j hij => (ind hij).comp fm fm
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := by
    intro i
    refine ⟨(fm.comp (meas i)).aemeasurable, (fm.comp (meas 0)).aemeasurable, ?_⟩
    change P.map (f ∘ Z i) = P.map (f ∘ Z 0)
    rw [← Measure.map_map fm (meas i), ← Measure.map_map fm (meas 0), law i, law 0]
  have hmean : (∫ ω, X 0 ω ∂P) = ∫ x, f x ∂ℓ := by
    rw [← law 0, integral_map (meas 0).aemeasurable fm.aestronglyMeasurable]
  filter_upwards [strong_law_ae X hint hindep hident] with ω hω
  rw [← hmean]
  refine hω.congr' (Eventually.of_forall fun r => ?_)
  simp [X, smul_eq_mul, div_eq_inv_mul]

/-- MCMC. For a chain with real transition matrix `K` (irreducible, hence
positive recurrent) and invariant law `μ`:
(horizontal) `(f(X₀)+⋯+f(Xₙ₋₁))/n → ∫ f dμ = E f(X)` a.s. for every
μ-integrable `f`; (vertical) if `K` is aperiodic, for bounded `f`, the mean of
an i.i.d. sample `Z₁,…,Z_r` of the law of `Xₙ` converges a.s. to
`∫ f d(law Xₙ)`, which tends to `∫ f dμ`; hence for every `ε > 0`, for all
`n` large enough and every such sample, a.s. the sample mean is eventually
within `ε` of `∫ f dμ`. -/
theorem source_mcmc_horizontal_vertical (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
    (hi : RealKernelIrreducible K) (sk : S.transition = realKernelENN K)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let ℓ := fun n => S.measure.map (fun ω => S.trajectory ω n)
    (CanonicalKernelRecurrent S.transition S.transition_row_sum ∧
      ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤) ∧
    (∀ f : E → ℝ, Integrable f μ → ∀ᵐ ω ∂S.measure,
      Tendsto (fun n : ℕ => pathRewardSum f n (S.trajectory ω) / (n : ℝ)) atTop
        (𝓝 (∫ y, f y ∂μ))) ∧
    ∀ z : E, sourceKernelPeriod K z = 1 → ∀ (f : E → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ x, f x ∂ℓ n) atTop (𝓝 (∫ x, f x ∂μ)) ∧
      (∀ n {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
        (Zs : ℕ → Ω' → E), (∀ i, Measurable (Zs i)) → (∀ i, P.map (Zs i) = ℓ n) →
        (Pairwise fun i j => IndepFun (Zs i) (Zs j) P) →
        ∀ᵐ ω ∂P, Tendsto (fun r : ℕ => (∑ i ∈ Finset.range r, f (Zs i ω)) / r) atTop
          (𝓝 (∫ x, f x ∂ℓ n))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω')
        [IsProbabilityMeasure P] (Zs : ℕ → Ω' → E), (∀ i, Measurable (Zs i)) →
        (∀ i, P.map (Zs i) = ℓ n) → (Pairwise fun i j => IndepFun (Zs i) (Zs j) P) →
        ∀ᵐ ω ∂P, ∀ᶠ r in atTop,
          |(∑ i ∈ Finset.range r, f (Zs i ω)) / r - ∫ x, f x ∂μ| < ε := by
  intro ℓ
  let := S.probability
  have irr (a b : E) : ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower S.transition n a b := by
    obtain ⟨n, h, hp⟩ := hi a b
    exact ⟨n, h, sk ▸ (realKernelPower_pos_iff_countableKernelPower_pos K hn
      (realKernelPower_bounds_and_convolution_summable K hn hr).2 _ _ _).mp hp⟩
  have invS : InvariantENNWeight S.transition (fun x => μ {x}) := sk ▸ inv
  have pr := irreducible_invariantProbability_positiveRecurrent S.transition S.transition_row_sum _
    invS (probabilityMeasure_atom_sum μ inferInstance) irr
  refine ⟨⟨pr.1, fun x => (pr.2 x).1⟩, ?_, ?_⟩
  · intro f hf
    exact (sourceMarkov_probability_invariant_time_strongLaw S irr
      (fun x => (sourceStateRecurrent_iff_actual_return _ _ x).mpr (pr.1 x)) μ inferInstance invS f hf).1
  · intro z aper f C hC
    have cv := (sourceMarkov_cv_aper_full_source_theorem S K hn hr hi z aper
      (fun x => by convert (pr.2 x).1 using 2; exact sk.symm) sk μ inferInstance inv).2 f ⟨C, hC⟩
    have samp : ∀ n {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
        (Zs : ℕ → Ω' → E), (∀ i, Measurable (Zs i)) → (∀ i, P.map (Zs i) = ℓ n) →
        (Pairwise fun i j => IndepFun (Zs i) (Zs j) P) →
        ∀ᵐ ω ∂P, Tendsto (fun r : ℕ => (∑ i ∈ Finset.range r, f (Zs i ω)) / r) atTop
          (𝓝 (∫ x, f x ∂ℓ n)) :=
      fun n _ _ P _ Zs m l ind => source_iid_sample_mean_tendsto P (ℓ n) Zs m l ind f C hC
    refine ⟨cv, samp, ?_⟩
    intro ε hε
    have ev := (Metric.tendsto_nhds.mp cv) (ε/2) (by linarith)
    filter_upwards [ev] with n hn' Ω' _ P _ Zs m l ind
    filter_upwards [samp n P Zs m l ind] with ω hω
    filter_upwards [(Metric.tendsto_nhds.mp hω) (ε/2) (by linarith)] with r hr'
    rw [Real.dist_eq] at hn' hr'
    calc |(∑ i ∈ Finset.range r, f (Zs i ω)) / r - ∫ x, f x ∂μ|
        ≤ |(∑ i ∈ Finset.range r, f (Zs i ω)) / r - ∫ x, f x ∂ℓ n| +
          |(∫ x, f x ∂ℓ n) - ∫ x, f x ∂μ| := abs_sub_le _ _ _
      _ < ε := by linarith

end ProSto.Markov
