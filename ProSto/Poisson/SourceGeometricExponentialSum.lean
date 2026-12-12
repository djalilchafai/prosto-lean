import ProSto.Poisson.GeometricExponentialSumFullSourceTheorem
import ProSto.Poisson.GeometricLaplaceConditioning
import ProSto.Poisson.SourceNegativeBinomialContraction
import ProSto.Poisson.ExponentialFiniteExpectation

/-! Source bindings for `ch-poisson.tex`, lemma `mix-gam-negbin` (Somme
géométrique d'exponentielles) and its proof, lines 1371–1395.

Indexing: the source family `(X_n)_{n≥1}` is the Lean family `X : ℕ → Ω → ℝ`
with source `X_{i+1}` = Lean `X i`; the source sum `X_1+⋯+X_Y` is the actual
random sum `∑ i ∈ Finset.range (Y ω), X i ω` (= `sourcePoissonArrival`). The
count `Y` is the original positive geometric variable, law
`Geo_{ℕ*}(p) = (geometricMeasure p).map Nat.succ`, with `p ∈ (0,1]`
(`p : unitInterval`, `p ≠ 0`), independent of the whole sequence. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual selected random sum `X_1+⋯+X_Y`. -/
def sourceGeometricSelectedSum (X : ℕ → Ω → ℝ) (Y : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (Y ω), X i ω

theorem sourceGeometricSelectedSum_measurable (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (Y : Ω → ℕ) (hY : Measurable Y) : Measurable (sourceGeometricSelectedSum X Y) := by
  have hF : Measurable (fun q : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range q.1, q.2 i) := by
    apply measurable_from_prod_countable_right (f := fun q : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range q.1, q.2 i)
    intro n
    dsimp only
    fun_prop
  exact hF.comp (hY.prodMk (measurable_pi_iff.mpr hX))

/-- Lemma `mix-gam-negbin` (lines 1371–1375): for i.i.d. `Exp(λ)` variables and an
independent `Y ~ Geo_{ℕ*}(p)`, `p ∈ (0,1]`, the actual sum `X_1+⋯+X_Y` has law
`Exp(pλ)`. -/
theorem source_geometric_exponential_sum_law
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (hYlaw : HasLaw Y ((geometricMeasure p).map Nat.succ) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) :
    HasLaw (sourceGeometricSelectedSum X Y) (expMeasure ((p : ℝ) * rate)) P :=
  mix_gam_negbin_full_source P X hX rate hr hlaw hind Y hY p hp hYlaw hYX

/-- First sentence of the proof (lines 1379–1381): for every `n ∈ ℕ*`,
`X_1+⋯+X_n ~ Gamma(n,λ)`, and `Gamma(n,λ) = Exp(λ)^{*n}` (the `n`-fold
convolution power, `positiveConvolutionPower _ (n-1)` being the `n`-fold one). -/
theorem source_exponential_partial_sum_gamma
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (n : ℕ) (hn : 1 ≤ n) :
    HasLaw (fun ω => ∑ i ∈ Finset.range n, X i ω) (gammaMeasure (n : ℝ) rate) P ∧
      gammaMeasure (n : ℝ) rate =
        (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) (n - 1) :
          Measure ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have h := hasLaw_partialSum_exp_iid P X rate hr hind hlaw m
    push_cast
    exact h
  · rw [Nat.add_sub_cancel, geoexp_gamma_convolution_power rate hr m]
    push_cast; rfl

/-- The `n`-th term (source index `n+1 ≥ 1`) of the displayed density series:
`λ^{n+1}/n! · x^n e^{-λx} · p(1-p)^n`. -/
def sourceGeometricGammaDensityTerm (rate p x : ℝ) (n : ℕ) : ℝ :=
  rate ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(rate * x)) * (p * (1 - p) ^ n)

/-- The displayed series identity (lines 1382–1385), for every `x ∈ ℝ₊`:
`∑_{n≥1} λ^n/(n-1)! x^{n-1} e^{-λx} p(1-p)^{n-1} = pλ e^{-pλx}`. -/
theorem source_geometric_gamma_density_series (rate p x : ℝ) :
    (∑' n : ℕ, sourceGeometricGammaDensityTerm rate p x n) =
      p * rate * Real.exp (-(p * rate * x)) := by
  have hterm (n : ℕ) : sourceGeometricGammaDensityTerm rate p x n =
      (p * rate * Real.exp (-(rate * x))) *
        ((rate * (1 - p) * x) ^ n / (n.factorial : ℝ)) := by
    simp only [sourceGeometricGammaDensityTerm]
    rw [pow_succ, mul_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hseries (z : ℝ) : (∑' n : ℕ, z ^ n / (n.factorial : ℝ)) = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hseries, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Lines 1381–1385: the density of `X_1+⋯+X_Y` is
`x ∈ ℝ₊ ↦ ∑_{n≥1} λ^n/(n-1)! x^{n-1}e^{-λx}p(1-p)^{n-1}`, and this equals
`pλ e^{-pλx}`. Stated as: the law of the actual sum is Lebesgue measure with
the displayed density on `ℝ₊` (zero on the negative half-line). -/
theorem source_geometric_exponential_sum_density
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (hYlaw : HasLaw Y ((geometricMeasure p).map Nat.succ) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) :
    P.map (sourceGeometricSelectedSum X Y) =
        volume.withDensity (fun x => if 0 ≤ x then
          ENNReal.ofReal (∑' n : ℕ, sourceGeometricGammaDensityTerm rate p x n) else 0) ∧
      ∀ x : ℝ, 0 ≤ x → (∑' n : ℕ, sourceGeometricGammaDensityTerm rate p x n) =
        (p : ℝ) * rate * Real.exp (-((p : ℝ) * rate * x)) := by
  refine ⟨?_, fun x _ => source_geometric_gamma_density_series rate p x⟩
  rw [(source_geometric_exponential_sum_law P X hX rate hr hlaw hind Y hY p hp hYlaw hYX).map_eq,
    expMeasure, gammaMeasure]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, source_geometric_gamma_density_series, gammaPDF_of_nonneg hx]
    congr 1
    simp [Real.Gamma_one]
  · rw [ite_eq_right hx, gammaPDF_of_neg (lt_of_not_ge hx)]

/-- Line 1386, «C'est un mélange géométrique de lois gammas»: the law of
`X_1+⋯+X_Y` is the geometric mixture `∑_{n≥1} p(1-p)^{n-1} Gamma(n,λ)`. -/
theorem source_geometric_exponential_sum_gamma_mixture
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (hYlaw : HasLaw Y ((geometricMeasure p).map Nat.succ) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) :
    P.map (sourceGeometricSelectedSum X Y) =
      Measure.sum (fun n : ℕ => ENNReal.ofReal ((1 - p : ℝ) ^ n * p) •
        gammaMeasure ((n : ℝ) + 1) rate) := by
  rw [(source_geometric_exponential_sum_law P X hX rate hr hlaw hind Y hY p hp hYlaw hYX).map_eq]
  exact (geometric_gamma_measure_mixture_eq_expMeasure p rate hr).symm

/-! ### Laplace transform display (lines 1386–1395) -/

/-- Mixing over an independent integer count (Fubini–Tonelli at the level of the
partition `{Y = n}`): for bounded measurable `F`,
`E F(Y,X) = ∑_n P(Y=n) E F(n,X)`. -/
theorem integral_indep_count_mixture
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (Y : Ω → ℕ) (hY : Measurable Y)
    (hYX : IndepFun Y (fun ω i => X i ω) P)
    (F : ℕ → (ℕ → ℝ) → ℝ) (hF : ∀ n, Measurable (F n)) (C : ℝ)
    (hC : ∀ n x, |F n x| ≤ C) :
    (∫ ω, F (Y ω) (fun i => X i ω) ∂P) =
      ∑' n : ℕ, P.real (Y ⁻¹' {n}) * ∫ ω, F n (fun i => X i ω) ∂P := by
  have hXm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hFm : Measurable (fun q : ℕ × (ℕ → ℝ) => F q.1 q.2) :=
    measurable_from_prod_countable_right (fun n => hF n)
  have hfm : Measurable (fun ω => F (Y ω) (fun i => X i ω)) := hFm.comp (hY.prodMk hXm)
  have hfint : Integrable (fun ω => F (Y ω) (fun i => X i ω)) P :=
    Integrable.of_bound hfm.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs]; exact hC _ _))
  have hU : (⋃ n : ℕ, Y ⁻¹' {n}) = Set.univ := by
    ext ω; simp
  have hsplit := integral_iUnion (μ := P) (f := fun ω => F (Y ω) (fun i => X i ω))
    (fun n => hY (measurableSet_singleton n))
    (fun i j hij => by
      refine Set.disjoint_left.2 ?_
      intro ω hi hj
      exact hij (hi.symm.trans hj))
    (by rw [hU]; exact hfint.integrableOn)
  rw [hU, setIntegral_univ] at hsplit
  rw [hsplit]
  apply tsum_congr
  intro n
  have h1 : (∫ ω in Y ⁻¹' {n}, F (Y ω) (fun i => X i ω) ∂P) =
      ∫ ω in Y ⁻¹' {n}, F n (fun i => X i ω) ∂P := by
    apply setIntegral_congr_fun (hY (measurableSet_singleton n))
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [hω]
  rw [h1, ← integral_indicator (hY (measurableSet_singleton n))]
  have h2 : (Y ⁻¹' {n}).indicator (fun ω => F n (fun i => X i ω)) =
      fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (Y ω) * F n (fun i => X i ω) := by
    funext ω
    by_cases h : Y ω = n <;> simp [Set.indicator, h]
  rw [h2]
  have hind : IndepFun (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (Y ω))
      (fun ω => F n (fun i => X i ω)) P :=
    hYX.comp (φ := fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) k)
      (measurable_of_countable _) (hF n)
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_of_countable (fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) k)).comp
      hY).aestronglyMeasurable
    ((hF n).comp hXm).aestronglyMeasurable]
  congr 1
  have h3 : (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (Y ω)) =
      (Y ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h : Y ω = n <;> simp [Set.indicator, h]
  rw [h3]
  simp [integral_indicator (hY (measurableSet_singleton n))]

/-- `E e^{-θ(X_1+⋯+X_n)} = (E e^{-θX_1})^n` for i.i.d. variables. -/
theorem integral_exp_neg_partial_sum_iid
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (θ : ℝ) (n : ℕ) :
    (∫ ω, Real.exp (-θ * ∑ i ∈ Finset.range n, X i ω) ∂P) =
      (∫ ω, Real.exp (-θ * X 0 ω) ∂P) ^ n := by
  have hfin : iIndepFun (fun (i : Fin n) ω => Real.exp (-θ * X i.val ω)) P :=
    (hind.precomp Fin.val_injective).comp (fun _ x => Real.exp (-θ * x))
      (fun _ => by fun_prop)
  have hprod : (fun ω => Real.exp (-θ * ∑ i ∈ Finset.range n, X i ω)) =
      fun ω => ∏ i : Fin n, Real.exp (-θ * X i.val ω) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum, ← Fin.prod_univ_eq_prod_range
      (fun i => Real.exp (-θ * X i ω))]
  rw [hprod, hfin.integral_fun_prod_eq_prod_integral
    (fun i => ((by fun_prop : Measurable (fun x : ℝ => Real.exp (-θ * x))).comp
      (hX i.val)).aestronglyMeasurable)]
  have hsame (i : ℕ) : (∫ ω, Real.exp (-θ * X i ω) ∂P) = ∫ ω, Real.exp (-θ * X 0 ω) ∂P := by
    have hc : AEStronglyMeasurable (fun x : ℝ => Real.exp (-θ * x)) (expMeasure rate) :=
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (-θ * x))).aestronglyMeasurable
    exact ((hlaw i).integral_comp hc).trans ((hlaw 0).integral_comp hc).symm
  simp only [hsame, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Laplace-transform display (lines 1386–1395), for every `θ > 0`:
`E e^{-θ(X_1+⋯+X_Y)} = E(E(e^{-θ(X_1+⋯+X_Y)} | Y)) = E((E e^{-θX_1})^Y)
 = ∑_{n≥1} p(1-p)^{n-1}(λ/(λ+θ))^n = pλ/(pλ+θ)`.
The conditional expectation given `σ(Y)` is identified a.e. with
`(E e^{-θX_1})^Y`, and `E e^{-θX_1} = λ/(λ+θ)`. -/
theorem source_geometric_exponential_sum_laplace
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (hYlaw : HasLaw Y ((geometricMeasure p).map Nat.succ) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) (θ : ℝ) (hθ : 0 < θ) :
    P[fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω) | MeasurableSpace.comap Y inferInstance]
        =ᵐ[P] (fun ω => (∫ ω', Real.exp (-θ * X 0 ω') ∂P) ^ (Y ω)) ∧
      (∫ ω, Real.exp (-θ * X 0 ω) ∂P) = rate / (rate + θ) ∧
      (∫ ω, Real.exp (-θ * sourceGeometricSelectedSum X Y ω) ∂P) =
        ∫ ω, P[fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω) |
          MeasurableSpace.comap Y inferInstance] ω ∂P ∧
      (∫ ω, Real.exp (-θ * sourceGeometricSelectedSum X Y ω) ∂P) =
        ∫ ω, (∫ ω', Real.exp (-θ * X 0 ω') ∂P) ^ (Y ω) ∂P ∧
      (∫ ω, (∫ ω', Real.exp (-θ * X 0 ω') ∂P) ^ (Y ω) ∂P) =
        ∑' n : ℕ, (p : ℝ) * (1 - p) ^ n * (rate / (rate + θ)) ^ (n + 1) ∧
      (∑' n : ℕ, (p : ℝ) * (1 - p) ^ n * (rate / (rate + θ)) ^ (n + 1)) =
        (p : ℝ) * rate / ((p : ℝ) * rate + θ) := by
  set r : ℝ := ∫ ω', Real.exp (-θ * X 0 ω') ∂P with hrdef
  have hr_val : r = rate / (rate + θ) := by
    exact ((hlaw 0).integral_comp
      (by fun_prop : Continuous (fun x : ℝ => Real.exp (-θ * x))).aestronglyMeasurable).trans
      (integral_exp_neg_mul_expMeasure hr hθ)
  have hr0 : 0 ≤ r := by rw [hr_val]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr_val, div_le_one (by linarith)]; linarith
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  -- the selected integrand as a bounded function of (Y, X)
  let F : ℕ → (ℕ → ℝ) → ℝ := fun n x => Real.exp (-θ * ∑ i ∈ Finset.range n, x i)
  have hF : ∀ n, Measurable (F n) := fun n => by
    simp only [F]
    exact Real.measurable_exp.comp
      ((Finset.measurable_sum (Finset.range n) (fun i _ => measurable_pi_apply i)).const_mul _)
  have hXnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := by
    intro i
    exact exponential_law_nonnegative_ae P (X i) rate (hlaw i)
  have hXnnall : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := ae_all_iff.mpr hXnn
  -- bounded version (truncate negative sums, irrelevant a.s.)
  let G : ℕ → (ℕ → ℝ) → ℝ := fun n x => min (F n x) 1
  have hG : ∀ n, Measurable (G n) := fun n => (hF n).min measurable_const
  have hGb : ∀ n x, |G n x| ≤ 1 := by
    intro n x
    rw [abs_le]; constructor
    · have : 0 < F n x := Real.exp_pos _
      simp only [G]; exact le_trans (by norm_num) (le_min this.le zero_le_one)
    · exact min_le_right _ _
  have hFG : ∀ n, ∀ᵐ ω ∂P, F n (fun i => X i ω) = G n (fun i => X i ω) := by
    intro n
    filter_upwards [hXnnall] with ω hω
    simp only [G, F]
    rw [min_eq_left]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ i ∈ Finset.range n, X i ω := Finset.sum_nonneg (fun i _ => hω i)
    nlinarith
  have hfG : (fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω)) =ᵐ[P]
      fun ω => G (Y ω) (fun i => X i ω) := by
    filter_upwards [hXnnall] with ω hω
    simp only [G, sourceGeometricSelectedSum]
    rw [min_eq_left]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ i ∈ Finset.range (Y ω), X i ω := Finset.sum_nonneg (fun i _ => hω i)
    nlinarith
  have hEF : ∀ n, (∫ ω, G n (fun i => X i ω) ∂P) = r ^ n := by
    intro n
    rw [← integral_congr_ae (hFG n)]
    exact integral_exp_neg_partial_sum_iid P X hX rate hlaw hind θ n
  have hYm : Measurable[MeasurableSpace.comap Y inferInstance] Y := comap_measurable Y
  have hmle : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hfm : Measurable (fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω)) :=
    Real.measurable_exp.comp (measurable_const.mul
      (sourceGeometricSelectedSum_measurable X hX Y hY))
  have hfint : Integrable (fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω)) P := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards [hfG] with ω hω
    rw [hω, Real.norm_eq_abs]; exact hGb _ _
  -- set integrals over `Y⁻¹' A` of the selected integrand and of `r^Y`
  have hgen : ∀ (H : ℕ → (ℕ → ℝ) → ℝ), (∀ n, Measurable (H n)) → (∀ n x, |H n x| ≤ 1) →
      ∀ A : Set ℕ, (∫ ω in Y ⁻¹' A, H (Y ω) (fun i => X i ω) ∂P) =
        ∑' n : ℕ, P.real (Y ⁻¹' {n}) *
          (A.indicator (fun _ => (1 : ℝ)) n * ∫ ω, H n (fun i => X i ω) ∂P) := by
    intro H hH hHb A
    have hA : MeasurableSet A := (Set.to_countable A).measurableSet
    rw [← integral_indicator (hY hA)]
    have heq : (Y ⁻¹' A).indicator (fun ω => H (Y ω) (fun i => X i ω)) =
        fun ω => (fun n x => A.indicator (fun _ => (1 : ℝ)) n * H n x) (Y ω) (fun i => X i ω) := by
      funext ω
      by_cases h : Y ω ∈ A <;> simp [Set.indicator, h]
    rw [heq, integral_indep_count_mixture P X hX Y hY hYX
      (fun n x => A.indicator (fun _ => (1 : ℝ)) n * H n x)
      (fun n => measurable_const.mul (hH n)) 1 (fun n x => by
        by_cases h : n ∈ A
        · simpa [Set.indicator, h] using hHb n x
        · simp [Set.indicator, h])]
    congr 1; funext n
    rw [integral_const_mul]
  have hrb : ∀ n : ℕ, |r ^ n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg hr0 n)]; exact pow_le_one₀ hr0 hr1
  have hset_f : ∀ A : Set ℕ, (∫ ω in Y ⁻¹' A, Real.exp (-θ * sourceGeometricSelectedSum X Y ω) ∂P) =
      ∑' n : ℕ, P.real (Y ⁻¹' {n}) * (A.indicator (fun _ => (1 : ℝ)) n * r ^ n) := by
    intro A
    rw [setIntegral_congr_ae (hY (Set.to_countable A).measurableSet)
      (hfG.mono (fun ω h _ => h)), hgen G hG hGb A]
    simp_rw [hEF]
  have hset_g : ∀ A : Set ℕ, (∫ ω in Y ⁻¹' A, r ^ (Y ω) ∂P) =
      ∑' n : ℕ, P.real (Y ⁻¹' {n}) * (A.indicator (fun _ => (1 : ℝ)) n * r ^ n) := by
    intro A
    rw [hgen (fun n _ => r ^ n) (fun n => measurable_const) (fun n _ => hrb n) A]
    simp
  have hgint : Integrable (fun ω => r ^ (Y ω)) P :=
    Integrable.of_bound ((measurable_of_countable (fun n : ℕ => r ^ n)).comp hY).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hrb _))
  have hcond : P[fun ω => Real.exp (-θ * sourceGeometricSelectedSum X Y ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] (fun ω => r ^ (Y ω)) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmle hfint
      (fun s _ _ => hgint.integrableOn) ?_ ?_).symm
    · intro s hs _
      obtain ⟨A, -, rfl⟩ := hs
      rw [hset_f, hset_g]
    · exact ((measurable_of_countable (fun n : ℕ => r ^ n)).comp hYm).aestronglyMeasurable
  have hEfg : (∫ ω, Real.exp (-θ * sourceGeometricSelectedSum X Y ω) ∂P) =
      ∫ ω, r ^ (Y ω) ∂P := by
    have h1 := hset_f Set.univ
    have h2 := hset_g Set.univ
    rw [Set.preimage_univ, setIntegral_univ] at h1 h2
    rw [h1, h2]
  have hEg : (∫ ω, r ^ (Y ω) ∂P) =
      ∑' n : ℕ, (p : ℝ) * (1 - p) ^ n * (rate / (rate + θ)) ^ (n + 1) := by
    have hc : AEStronglyMeasurable (fun n : ℕ => r ^ n) ((geometricMeasure p).map Nat.succ) :=
      (measurable_of_countable _).aestronglyMeasurable
    rw [show (∫ ω, r ^ (Y ω) ∂P) = ∫ n, r ^ n ∂((geometricMeasure p).map Nat.succ) from
      hYlaw.integral_comp hc]
    rw [integral_map (measurable_of_countable Nat.succ).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_geometricMeasure hp]
    congr 1; funext n
    rw [hr_val, smul_eq_mul, Nat.succ_eq_add_one]; ring
  refine ⟨hcond, hr_val, (integral_condExp hmle).symm, hEfg, hEg, ?_⟩
  exact geometric_selected_laplace_series (p : ℝ) rate θ hp0 p.2.2 hr hθ

end ProSto.Poisson
end
