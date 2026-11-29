import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonNaturalPast
import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! Source bindings for `ch-poisson.tex`, example `ppc` (Processus de Poisson
composé, lines 1212–1226) and example `pcm` (Poissonisation d'une chaîne de Markov
à temps discret, lines 1337–1359).

`PPS(0,λ)` is the project's literal definition `PpsSourceCounting P N λ`: almost
surely `N_t` (`t ≥ 0`) is the counting map of an i.i.d. `Exp(λ)` waiting
sequence. «`N` indépendant de `Z`» is `IndepFun (trajectory of Z) N P`, the
independence of the two processes (as random elements of the product spaces).
Conditional probabilities given `{Z_{N_0} = x}` are elementary conditional
probabilities `P(A ∩ B)/P(B)` with `P(B) ≠ 0`, as in the chapter's convention.
The Fubini–Tonelli step is `sourcePoissonization_joint_measure`. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weight `e^{-λt}(λt)^n/n!`. -/
def sourcePoissonWeight (rate t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(rate * t)) * (rate * t) ^ n / (n.factorial : ℝ)

theorem sourcePoissonWeight_eq_ofReal (rate t : ℝ) (h : 0 ≤ rate * t) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-((⟨rate * t, h⟩ : ℝ≥0) : ℝ)) * ((⟨rate * t, h⟩ : ℝ≥0) : ℝ) ^ n /
      (n.factorial : ℝ)) = ENNReal.ofReal (sourcePoissonWeight rate t n) := rfl

/-- «le fait que `N_t ∼ Poi(λt)`»: for a `PPS(0,λ)` and `t ≥ 0`, `N_t` has law
`Poi(λt)`, and `N_0 = 0` almost surely. -/
theorem source_pps_count_poisson_law (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => N ω t) (poissonMeasure ⟨rate * t, mul_nonneg hr.le ht⟩) P ∧
      (∀ᵐ ω ∂P, N ω 0 = 0) := by
  obtain ⟨E, hEm, hEl, hEi, hEq⟩ := hN
  refine ⟨?_, ?_⟩
  · apply (sourcePoisson_count_has_poisson_law P E hEm rate hr hEl hEi t ht).congr
    filter_upwards [hEq] with ω hω
    exact hω t ht
  · filter_upwards [hEq, sourcePoisson_clock_good_ae P E rate hr hEl hEi] with ω hω hg
    rw [hω 0 le_rfl]
    exact sourcePoissonCount_zero _ hg.1 hg.2

/-- The Fubini–Tonelli step: for an integer variable `M ∼ Poi(r)` independent of a
sequence `(V_n)`, `P(V_M ∈ B) = ∑_n e^{-r} r^n/n! · P(V_n ∈ B)`. -/
theorem sourcePoissonization_joint_measure (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Type*} [MeasurableSpace F] (V : ℕ → Ω → F) (hV : ∀ n, Measurable (V n))
    (M : Ω → ℕ) (hM : Measurable M) (r : ℝ≥0) (hMlaw : HasLaw M (poissonMeasure r) P)
    (hind : IndepFun (fun ω n => V n ω) M P) (B : Set F) (hB : MeasurableSet B) :
    P {ω | V (M ω) ω ∈ B} =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) * P {ω | V n ω ∈ B} := by
  have hset : {ω | V (M ω) ω ∈ B} = ⋃ n, (V n ⁻¹' B ∩ M ⁻¹' {n}) := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n => V n ⁻¹' B ∩ M ⁻¹' {n}) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    intro ω hi hj
    exact hij (hi.2.symm.trans hj.2)
  rw [hset, measure_iUnion hdisj (fun n => (hV n hB).inter (hM (measurableSet_singleton n)))]
  apply tsum_congr
  intro n
  have hi : IndepFun (V n) M P :=
    hind.comp (φ := fun v : ℕ → F => v n) (ψ := id) (measurable_pi_apply n) measurable_id
  rw [hi.measure_inter_preimage_eq_mul _ _ hB (measurableSet_singleton n), mul_comm]
  congr 1
  rw [← poissonMeasure_singleton r n]
  exact hMlaw.measure_eq (measurableSet_singleton n)

/-- Common setup: replace `N_t`, `N_0` by the measurable counting map of the waits. -/
theorem sourcePps_measurable_version (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Type*} [MeasurableSpace F] (Y : Ω → F)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (hind : IndepFun Y N P) (t : ℝ) (ht : 0 ≤ t) :
    ∃ M : Ω → ℕ, Measurable M ∧ (∀ᵐ ω ∂P, N ω t = M ω) ∧
      HasLaw M (poissonMeasure ⟨rate * t, mul_nonneg hr.le ht⟩) P ∧ IndepFun Y M P := by
  obtain ⟨E, hEm, hEl, hEi, hEq⟩ := hN
  refine ⟨fun ω => sourcePoissonCount (fun i => E i ω) t,
    (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hEm),
    hEq.mono (fun ω h => h t ht),
    sourcePoisson_count_has_poisson_law P E hEm rate hr hEl hEi t ht, ?_⟩
  have h1 : IndepFun Y (fun ω => N ω t) P :=
    hind.comp (φ := id) (ψ := fun f : ℝ → ℕ => f t) measurable_id (measurable_pi_apply t)
  exact h1.congr (Filter.EventuallyEq.refl _ _) (hEq.mono (fun ω h => h t ht))

open ProSto.Markov in
/-- Example `pcm`, lines 1354–1359: for a Markov chain `Z` with kernel `P` and an
independent `PPS(0,λ)` `N`, for all `t ≥ 0` and states `x, y` with
`P(Z_{N_0} = x) ≠ 0`,
`P(Z_{N_t} = y | Z_{N_0} = x) = e^{-λt} ∑_n (λt)^n/n! P^n(x,y)`. -/
theorem source_poissonized_chain_kernel {E : Type*} [MeasurableSpace E] [Countable E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : PpsSourceCounting S.measure N rate) (hind : IndepFun S.trajectory N S.measure)
    (t : ℝ) (ht : 0 ≤ t) (x y : E)
    (hx : S.measure {ω | S.trajectory ω (N ω 0) = x} ≠ 0) :
    S.measure {ω | S.trajectory ω (N ω 0) = x} = S.initialLaw x ∧
    S.measure {ω | S.trajectory ω (N ω 0) = x ∧ S.trajectory ω (N ω t) = y} /
        S.measure {ω | S.trajectory ω (N ω 0) = x} =
      ∑' n : ℕ, ENNReal.ofReal (sourcePoissonWeight rate t n) *
        countableKernelPower S.transition n x y := by
  have := S.probability
  have hZ : ∀ k, Measurable (fun ω => S.trajectory ω k) :=
    fun k => (measurable_pi_apply k).comp S.measurable_trajectory
  obtain ⟨-, hN0⟩ := source_pps_count_poisson_law S.measure N rate hr hN t ht
  obtain ⟨M, hMm, hNM, hMlaw, hMind⟩ :=
    sourcePps_measurable_version S.measure S.trajectory N rate hr hN hind t ht
  have hden : S.measure {ω | S.trajectory ω (N ω 0) = x} = S.initialLaw x := by
    rw [← S.initial_atom x]
    apply measure_congr
    filter_upwards [hN0] with ω hω
    simp [hω]
  have hnum : S.measure {ω | S.trajectory ω (N ω 0) = x ∧ S.trajectory ω (N ω t) = y} =
      S.measure {ω | (S.trajectory ω 0, S.trajectory ω (M ω)) ∈ ({(x, y)} : Set (E × E))} := by
    apply measure_congr
    filter_upwards [hN0, hNM] with ω h0 hM
    simp [h0, hM]
  have hjoint := sourcePoissonization_joint_measure S.measure
    (fun n ω => (S.trajectory ω 0, S.trajectory ω n)) (fun n => (hZ 0).prodMk (hZ n))
    M hMm _ hMlaw
    (hMind.comp (φ := fun z : ℕ → E => fun n => (z 0, z n)) (ψ := id)
      (measurable_pi_iff.mpr (fun n => (measurable_pi_apply 0).prodMk (measurable_pi_apply n)))
      measurable_id)
    {(x, y)} (measurableSet_singleton _)
  refine ⟨hden, ?_⟩
  rw [hnum, hjoint, hden]
  have hx' : S.initialLaw x ≠ 0 := hden ▸ hx
  have hfin : S.initialLaw x ≠ ∞ := by rw [← S.initial_atom x]; exact measure_ne_top _ _
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  have h := sourceMarkovProcess_initial_final_joint S n x y
  have hset : {ω | (S.trajectory ω 0, S.trajectory ω n) ∈ ({(x, y)} : Set (E × E))} =
      {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} := by
    ext ω; simp
  rw [hset, h, mul_left_comm, ← mul_assoc (S.initialLaw x)⁻¹,
    ENNReal.inv_mul_cancel hx' hfin, one_mul]
  rfl

/-- Lines 1344–1347: with `N` the counting process of i.i.d. `Exp(λ)` waits
`(W_k)` (jump times `T_n = W_0+⋯+W_{n-1}`), almost surely for every `t ≥ 0`,
`Z_{N_t} = Z_n` on `{T_n ≤ t < T_{n+1}}`. -/
theorem source_poissonized_chain_on_bracket (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type*} (Z : ℕ → Ω → E) (W : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hWl : ∀ k, HasLaw (W k) (expMeasure rate) P) (hWi : iIndepFun W P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (n : ℕ), 0 ≤ t →
      sourcePoissonArrival (fun k => W k ω) n ≤ t →
      t < sourcePoissonArrival (fun k => W k ω) (n + 1) →
        Z (sourcePoissonCount (fun k => W k ω) t) ω = Z n ω := by
  filter_upwards [sourcePoisson_clock_good_ae P W rate hr hWl hWi] with ω hg
  intro t n ht h1 h2
  rw [(sourcePoissonCount_eq_iff_bracket _ t ht hg.1 hg.2 n).mpr ⟨h1, h2⟩]

/-! ### Compound Poisson process on a group (example `ppc`) -/

/-- The ordered product `ε_1⋯ε_n` (Lean `e 0 * ⋯ * e (n-1)`). -/
def sourceWalkProd {G : Type*} [Monoid G] (e : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => sourceWalkProd e n * e n

theorem sourceWalkProd_congr {G : Type*} [Monoid G] (e e' : ℕ → G) (n : ℕ)
    (h : ∀ i < n, e i = e' i) : sourceWalkProd e n = sourceWalkProd e' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sourceWalkProd]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem measurable_sourceWalkProd {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableMul₂ G] (n : ℕ) : Measurable (fun e : ℕ → G => sourceWalkProd e n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.mul (measurable_pi_apply n)

/-- The `n`-fold multiplicative convolution power `η^{*n}` (`η^{*0} = δ_e`). -/
def sourceMConvPow {G : Type*} [Monoid G] [MeasurableSpace G] (η : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 1
  | n + 1 => sourceMConvPow η n ∗ₘ η

/-- The law of `ε_1⋯ε_n` is `η^{*n}`, for independent `ε_i ∼ η`. -/
theorem sourceWalkProd_hasLaw {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → G) (hε : ∀ k, Measurable (ε k)) (η : Measure G) [IsProbabilityMeasure η]
    (hl : ∀ k, HasLaw (ε k) η P) (hi : iIndepFun ε P) (n : ℕ) :
    HasLaw (fun ω => sourceWalkProd (fun i => ε i ω) n) (sourceMConvPow η n) P ∧
      IsProbabilityMeasure (sourceMConvPow η n) := by
  induction n with
  | zero =>
    refine ⟨⟨measurable_const.aemeasurable, ?_⟩, ?_⟩
    · simp [sourceWalkProd, sourceMConvPow, Measure.map_const]
    · simp only [sourceMConvPow]; infer_instance
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hProd : IndepFun (fun ω => sourceWalkProd (fun i => ε i ω) n) (ε n) P := by
      have h := hi.indepFun_finset (Finset.range n) {n} (by simp) hε
      let Φ : (↥(Finset.range n) → G) → G := fun v =>
        sourceWalkProd (fun i => if h : i ∈ Finset.range n then v ⟨i, h⟩ else 1) n
      have hΦ : Measurable Φ := by
        apply (measurable_sourceWalkProd n).comp
        rw [measurable_pi_iff]
        intro i
        by_cases hi' : i ∈ Finset.range n
        · simp only [hi', dite_true]; exact measurable_pi_apply _
        · simp only [hi', dite_false]; exact measurable_const
      have hψ : Measurable (fun v : ↥({n} : Finset ℕ) → G => v ⟨n, Finset.mem_singleton_self n⟩) :=
        measurable_pi_apply _
      have h2 := h.comp hΦ hψ
      convert h2 using 1
      · funext ω
        simp only [Function.comp, Φ]
        apply sourceWalkProd_congr
        intro i hi'
        simp [Finset.mem_range.mpr hi']
      · rfl
    have hm := hProd.hasLaw_fun_mul ih1 (hl n)
    refine ⟨hm, ?_⟩
    simp only [sourceMConvPow]
    have : IsProbabilityMeasure (P.map (fun ω => sourceWalkProd (fun i => ε i ω) n * ε n ω)) :=
      inferInstance
    rw [hm.map_eq] at this
    exact this

theorem sourceWalkProd_telescope {G : Type*} [Group G] (z : ℕ → G) (n : ℕ) :
    z n = z 0 * sourceWalkProd (fun k => (z k)⁻¹ * z (k + 1)) n := by
  induction n with
  | zero => simp [sourceWalkProd]
  | succ n ih =>
    simp only [sourceWalkProd]
    rw [← mul_assoc, ← ih, mul_inv_cancel_left]

/-- Example `ppc`, lines 1212–1226: `E` a group (with measurable multiplication and
measurable points), `(Z_n)` a right random walk whose increments
`ε_{n+1} = Z_n^{-1}Z_{n+1}` are i.i.d. of law `η` and independent of `Z_0`, and
`N` an independent `PPS(0,λ)`. Then `Z_{N_t} = Z_0 ε_1⋯ε_{N_t}`, and for every
`t ≥ 0` and `x, y` with `P(Z_{N_0} = x) ≠ 0`,
`P(Z_{N_t}=y | Z_{N_0}=x) = e^{-λt}∑_n (λt)^n/n! P(xε_1⋯ε_n=y)
 = e^{-λt}∑_n (λt)^n/n! η^{*n}(x^{-1}y)`. -/
theorem source_compound_poisson_kernel {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → G) (hZ : ∀ n, Measurable (Z n))
    (η : Measure G) [IsProbabilityMeasure η]
    (hεm : ∀ k, Measurable (fun ω => (Z k ω)⁻¹ * Z (k + 1) ω))
    (hεl : ∀ k, HasLaw (fun ω => (Z k ω)⁻¹ * Z (k + 1) ω) η P)
    (hεi : iIndepFun (fun k ω => (Z k ω)⁻¹ * Z (k + 1) ω) P)
    (hZ0 : IndepFun (Z 0) (fun ω k => (Z k ω)⁻¹ * Z (k + 1) ω) P)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (hind : IndepFun (fun ω n => Z n ω) N P)
    (t : ℝ) (ht : 0 ≤ t) (x y : G) (hx : P {ω | Z (N ω 0) ω = x} ≠ 0) :
    (∀ ω, Z (N ω t) ω = Z 0 ω * sourceWalkProd (fun k => (Z k ω)⁻¹ * Z (k + 1) ω) (N ω t)) ∧
    P {ω | Z (N ω 0) ω = x ∧ Z (N ω t) ω = y} / P {ω | Z (N ω 0) ω = x} =
      ∑' n : ℕ, ENNReal.ofReal (sourcePoissonWeight rate t n) *
        P {ω | x * sourceWalkProd (fun k => (Z k ω)⁻¹ * Z (k + 1) ω) n = y} ∧
    (∑' n : ℕ, ENNReal.ofReal (sourcePoissonWeight rate t n) *
        P {ω | x * sourceWalkProd (fun k => (Z k ω)⁻¹ * Z (k + 1) ω) n = y}) =
      ∑' n : ℕ, ENNReal.ofReal (sourcePoissonWeight rate t n) * sourceMConvPow η n {x⁻¹ * y} := by
  set ε : ℕ → Ω → G := fun k ω => (Z k ω)⁻¹ * Z (k + 1) ω with hεdef
  have hWm : ∀ n, Measurable (fun ω => sourceWalkProd (fun k => ε k ω) n) := fun n =>
    (measurable_sourceWalkProd n).comp (measurable_pi_iff.mpr hεm)
  obtain ⟨-, hN0⟩ := source_pps_count_poisson_law P N rate hr hN t ht
  obtain ⟨M, hMm, hNM, hMlaw, hMind⟩ :=
    sourcePps_measurable_version P (fun ω n => Z n ω) N rate hr hN hind t ht
  have htel : ∀ ω n, Z n ω = Z 0 ω * sourceWalkProd (fun k => ε k ω) n :=
    fun ω n => sourceWalkProd_telescope (fun k => Z k ω) n
  -- joint law of (Z_0, ε_1⋯ε_n): P(Z_0 = x, Z_n = y) = P(Z_0 = x) P(x ε_1⋯ε_n = y)
  have hpair : ∀ n, P {ω | Z 0 ω = x ∧ Z n ω = y} =
      P {ω | Z 0 ω = x} * P {ω | x * sourceWalkProd (fun k => ε k ω) n = y} := by
    intro n
    have hset : {ω | Z 0 ω = x ∧ Z n ω = y} =
        Z 0 ⁻¹' {x} ∩ (fun ω => sourceWalkProd (fun k => ε k ω) n) ⁻¹' {w | x * w = y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [htel ω n]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1.symm ▸ h2⟩
    have hi : IndepFun (Z 0) (fun ω => sourceWalkProd (fun k => ε k ω) n) P :=
      hZ0.comp (φ := id) (ψ := fun e : ℕ → G => sourceWalkProd e n) measurable_id
        (measurable_sourceWalkProd n)
    have hB : MeasurableSet {w : G | x * w = y} :=
      (measurable_const_mul x) (measurableSet_singleton y)
    rw [hset, hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x) hB]
    rfl
  have hden : P {ω | Z (N ω 0) ω = x} = P {ω | Z 0 ω = x} := by
    apply measure_congr
    filter_upwards [hN0] with ω hω
    simp [hω]
  have hnum : P {ω | Z (N ω 0) ω = x ∧ Z (N ω t) ω = y} =
      P {ω | (Z 0 ω, Z (M ω) ω) ∈ ({(x, y)} : Set (G × G))} := by
    apply measure_congr
    filter_upwards [hN0, hNM] with ω h0 hM
    simp [h0, hM]
  have hjoint := sourcePoissonization_joint_measure P
    (fun n ω => (Z 0 ω, Z n ω)) (fun n => (hZ 0).prodMk (hZ n)) M hMm _ hMlaw
    (hMind.comp (φ := fun z : ℕ → G => fun n => (z 0, z n)) (ψ := id)
      (measurable_pi_iff.mpr (fun n => (measurable_pi_apply 0).prodMk (measurable_pi_apply n)))
      measurable_id)
    {(x, y)} (measurableSet_singleton _)
  refine ⟨fun ω => htel ω _, ?_, ?_⟩
  · rw [hnum, hjoint, hden]
    have hx' : P {ω | Z 0 ω = x} ≠ 0 := hden ▸ hx
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    have hset : {ω | (Z 0 ω, Z n ω) ∈ ({(x, y)} : Set (G × G))} =
        {ω | Z 0 ω = x ∧ Z n ω = y} := by ext ω; simp
    rw [hset, hpair n, mul_left_comm,
      ← mul_assoc (P {ω | Z 0 ω = x})⁻¹, ENNReal.inv_mul_cancel hx' (measure_ne_top _ _), one_mul]
    rfl
  · apply tsum_congr
    intro n
    congr 1
    have hlaw := (sourceWalkProd_hasLaw P ε hεm η hεl hεi n).1
    have hs : {ω | x * sourceWalkProd (fun k => ε k ω) n = y} =
        (fun ω => sourceWalkProd (fun k => ε k ω) n) ⁻¹' {x⁻¹ * y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h, inv_mul_cancel_left]
      · intro h; rw [h, mul_inv_cancel_left]
    rw [hs]
    exact hlaw.measure_eq (measurableSet_singleton _)

/-- Example `ppc`, lines 1227–1229: if `η({e}) = 0`, the jump times of
`t ↦ Z_{N_t}` are those of the underlying Poisson process: almost surely, for every
`t > 0`, `t ↦ Z_{N_t}` is constant on a left neighbourhood of `t` iff `N` is
(i.e. `Z_{N_{t-}} ≠ Z_{N_t}` iff `N_{t-} ≠ N_t`). Only the laws of the increments
(not their independence) are used. -/
theorem source_compound_poisson_jump_times {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → G)
    (η : Measure G) (hεl : ∀ k, HasLaw (fun ω => (Z k ω)⁻¹ * Z (k + 1) ω) η P)
    (hηe : η {1} = 0)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      ((∀ᶠ u in nhdsWithin t (Set.Iio t), Z (N ω u) ω = Z (N ω t) ω) ↔
        (∀ᶠ u in nhdsWithin t (Set.Iio t), N ω u = N ω t)) := by
  obtain ⟨E, hEm, hEl, hEi, hEq⟩ := hN
  have hne : ∀ᵐ ω ∂P, ∀ k, Z (k + 1) ω ≠ Z k ω := by
    rw [ae_all_iff]
    intro k
    have h0 : P {ω | (Z k ω)⁻¹ * Z (k + 1) ω = 1} = 0 := by
      rw [(hεl k).measure_eq (p := fun g : G => g = 1) (measurableSet_singleton 1)]
      exact (show η {g : G | g = 1} = η {1} from rfl) ▸ hηe
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω heq
    apply hω
    simp [heq]
  filter_upwards [hEq, sourcePoisson_clock_good_ae P E rate hr hEl hEi, hne]
    with ω hω hg hz
  intro t ht
  set w : ℕ → ℝ := fun i => E i ω
  have hmono := sourcePoissonArrival_strictMono w hg.1
  have hcnt : ∀ u : ℝ, 0 ≤ u → ∀ n, N ω u = n ↔
      sourcePoissonArrival w n ≤ u ∧ u < sourcePoissonArrival w (n + 1) := by
    intro u hu n
    rw [hω u hu]
    exact sourcePoissonCount_eq_iff_bracket w u hu hg.1 hg.2 n
  set n := N ω t
  have hb := (hcnt t ht.le n).mp rfl
  have hT0 : sourcePoissonArrival w 0 = 0 := by simp [sourcePoissonArrival]
  rcases lt_or_eq_of_le hb.1 with hlt | heq
  · -- no jump at t
    have hev : ∀ᶠ u in nhdsWithin t (Set.Iio t), N ω u = n := by
      have hmem : Set.Ioo (sourcePoissonArrival w n) t ∈ nhdsWithin t (Set.Iio t) :=
        Ioo_mem_nhdsLT hlt
      filter_upwards [hmem] with u hu
      have hu0 : 0 ≤ u := le_trans (by
        rw [← hT0]; exact hmono.monotone (Nat.zero_le n)) hu.1.le
      exact (hcnt u hu0 n).mpr ⟨hu.1.le, lt_trans hu.2 hb.2⟩
    constructor
    · intro _; exact hev
    · intro _; filter_upwards [hev] with u hu; rw [hu]
  · -- jump at t = T_n, n ≥ 1
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (n := n) (by
        intro h0; rw [h0, hT0] at heq; linarith) with ⟨k, hk⟩
      exact ⟨k, hk⟩
    have hTk : sourcePoissonArrival w k < t := by
      rw [← heq, hk]; exact hmono (Nat.lt_succ_self k)
    have hev : ∀ᶠ u in nhdsWithin t (Set.Iio t), N ω u = k := by
      filter_upwards [Ioo_mem_nhdsLT hTk] with u hu
      have hu0 : 0 ≤ u := le_trans (by
        rw [← hT0]; exact hmono.monotone (Nat.zero_le k)) hu.1.le
      exact (hcnt u hu0 k).mpr ⟨hu.1.le, by rw [← hk, heq]; exact hu.2⟩
    have hbot : (nhdsWithin t (Set.Iio t)).NeBot := inferInstance
    constructor
    · intro h
      exfalso
      have : ∀ᶠ u in nhdsWithin t (Set.Iio t), False := by
        filter_upwards [h, hev] with u h1 h2
        rw [h2, hk] at h1
        exact hz k h1.symm
      exact Filter.eventually_false_iff_eq_bot.mp this |> hbot.ne
    · intro h
      exfalso
      have : ∀ᶠ u in nhdsWithin t (Set.Iio t), False := by
        filter_upwards [h, hev] with u h1 h2
        rw [h2] at h1
        omega
      exact Filter.eventually_false_iff_eq_bot.mp this |> hbot.ne

end ProSto.Poisson
end
