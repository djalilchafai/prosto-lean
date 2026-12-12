import ProSto.Poisson.SourcePoissonizedChain
import ProSto.Poisson.PpsPoissonUnitMoments
import ProSto.Poisson.InsuranceCompoundPoissonCharacteristic

/-! Source bindings for `ch-poisson.tex`, remark `waldfor` (Formules de Wald,
lines 1235–1254): Wald's identity for a random number of summands independent of
the summands, its footnote proof, the conditional form, and the mean of a real
compound Poisson process.

Indexing: Lean `ε k` is the source `ε_{k+1}`, so the source sum
`ε_1+⋯+ε_T` is `∑ k ∈ Finset.range (T ω), ε k ω`. The summands are only assumed
identically distributed and integrable (the source's i.i.d. hypothesis is
stronger), and `T` independent of the whole sequence `(ε_n)`. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The partial sums `S_n = ε_1+⋯+ε_n`. -/
def sourceWaldPartialSum (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ε k ω

/-- The random sum `ε_1+⋯+ε_T`. -/
def sourceWaldRandomSum (ε : ℕ → Ω → ℝ) (T : Ω → ℕ) (ω : Ω) : ℝ :=
  sourceWaldPartialSum ε (T ω) ω

theorem sourceWaldPartialSum_measurable (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k)) (n : ℕ) :
    Measurable (sourceWaldPartialSum ε n) :=
  Finset.measurable_sum _ (fun k _ => hε k)

theorem sourceWaldRandomSum_measurable (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k))
    (T : Ω → ℕ) (hT : Measurable T) : Measurable (sourceWaldRandomSum ε T) := by
  have hF : Measurable (fun q : ℕ × Ω => sourceWaldPartialSum ε q.1 q.2) :=
    measurable_from_prod_countable_right (f := fun q : ℕ × Ω => sourceWaldPartialSum ε q.1 q.2)
      (fun n => sourceWaldPartialSum_measurable ε hε n)
  exact hF.comp (hT.prodMk measurable_id)

/-- Lintegral mixing over an independent integer variable (Tonelli). -/
theorem lintegral_indep_count_mixture (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Type*} [MeasurableSpace F] (T : Ω → ℕ) (hT : Measurable T)
    (Y : Ω → F) (hY : Measurable Y) (hTY : IndepFun T Y P)
    (G : ℕ → F → ℝ≥0∞) (hG : ∀ n, Measurable (G n)) :
    (∫⁻ ω, G (T ω) (Y ω) ∂P) = ∑' n : ℕ, P (T ⁻¹' {n}) * ∫⁻ ω, G n (Y ω) ∂P := by
  have hU : (⋃ n : ℕ, T ⁻¹' {n}) = Set.univ := by ext ω; simp
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion (fun n => hT (measurableSet_singleton n))
    (fun i j hij => Set.disjoint_left.2 (fun ω hi hj => hij (hi.symm.trans hj)))]
  apply tsum_congr
  intro n
  rw [setLIntegral_congr_fun (hT (measurableSet_singleton n))
    (g := fun ω => G n (Y ω)) (fun ω hω => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω])]
  rw [← lintegral_indicator (hT (measurableSet_singleton n))]
  have h2 : (T ⁻¹' {n}).indicator (fun ω => G n (Y ω)) =
      fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω) * G n (Y ω) := by
    funext ω; by_cases h : T ω = n <;> simp [Set.indicator, h]
  rw [h2]
  rw [show (∫⁻ ω, ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω) * G n (Y ω) ∂P) =
      ∫⁻ ω, ((fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω)) *
        (fun ω => G n (Y ω))) ω ∂P from rfl]
  have hf : Measurable (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω)) :=
    (measurable_of_countable (fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) k)).comp hT
  have hg' : Measurable (fun ω => G n (Y ω)) := (hG n).comp hY
  have hind : IndepFun (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω))
      (fun ω => G n (Y ω)) P :=
    hTY.comp (φ := fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) k)
      (measurable_of_countable _) (hG n)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg' hind]
  congr 1
  have h3 : (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) (T ω)) =
      (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω; by_cases h : T ω = n <;> simp [Set.indicator, h]
  rw [h3, lintegral_indicator (hT (measurableSet_singleton n))]
  simp

/-- Set integrals over `{T ∈ A}` split along `{T = n}` (no independence needed). -/
theorem setIntegral_preimage_count_split (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℕ) (hT : Measurable T) (f : Ω → ℝ) (hf : Integrable f P) (A : Set ℕ) :
    (∫ ω in T ⁻¹' A, f ω ∂P) =
      ∑' n : ℕ, A.indicator (fun _ => (1 : ℝ)) n * ∫ ω in T ⁻¹' {n}, f ω ∂P := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  let s : ℕ → Set Ω := fun n => T ⁻¹' {n} ∩ T ⁻¹' A
  have hU : (⋃ n, s n) = T ⁻¹' A := by ext ω; simp [s]
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    (hT (measurableSet_singleton n)).inter (hT hA)
  rw [← hU, integral_iUnion hsm
    (fun i j hij => Set.disjoint_left.2 (fun ω hi hj => hij (hi.1.symm.trans hj.1)))
    hf.integrableOn]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ A
  · have : s n = T ⁻¹' {n} := by
      ext ω; simp only [s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, h ▸ hn⟩
    rw [this]; simp [hn]
  · have : s n = ∅ := by
      ext ω; simp only [s, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h; rw [h]; exact hn
    rw [this]; simp [hn]

/-- `∫_{T=n} g(Y) = P(T=n) E g(Y)` for `T` independent of `Y`. -/
theorem setIntegral_count_indep (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Type*} [MeasurableSpace F] (T : Ω → ℕ) (hT : Measurable T)
    (Y : Ω → F) (hY : Measurable Y) (hTY : IndepFun T Y P)
    (g : F → ℝ) (hg : Measurable g) (n : ℕ) :
    (∫ ω in T ⁻¹' {n}, g (Y ω) ∂P) = P.real (T ⁻¹' {n}) * ∫ ω, g (Y ω) ∂P := by
  rw [← integral_indicator (hT (measurableSet_singleton n))]
  have h2 : (T ⁻¹' {n}).indicator (fun ω => g (Y ω)) =
      fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (T ω) * g (Y ω) := by
    funext ω; by_cases h : T ω = n <;> simp [Set.indicator, h]
  have hind : IndepFun (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (T ω))
      (fun ω => g (Y ω)) P :=
    hTY.comp (φ := fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) k)
      (measurable_of_countable _) hg
  rw [h2, hind.integral_fun_mul_eq_mul_integral
    ((measurable_of_countable (fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) k)).comp
      hT).aestronglyMeasurable (hg.comp hY).aestronglyMeasurable]
  congr 1
  have h3 : (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℝ)) (T ω)) =
      (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h : T ω = n <;> simp [Set.indicator, h]
  rw [h3]
  simp [integral_indicator (hT (measurableSet_singleton n))]

/-- `E(S_n) = n E(ε_1)` and `E|S_n| ≤ n E|ε_1|` (lintegral form). -/
theorem sourceWaldPartialSum_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k))
    (hid : ∀ k, IdentDistrib (ε k) (ε 0) P P) (hint : Integrable (ε 0) P) (n : ℕ) :
    Integrable (sourceWaldPartialSum ε n) P ∧
    (∫ ω, sourceWaldPartialSum ε n ω ∂P) = n * ∫ ω, ε 0 ω ∂P ∧
    (∫⁻ ω, ∑ k ∈ Finset.range n, ‖ε k ω‖ₑ ∂P) = n * ∫⁻ ω, ‖ε 0 ω‖ₑ ∂P := by
  have hik : ∀ k, Integrable (ε k) P := fun k => (hid k).integrable_iff.mpr hint
  refine ⟨integrable_finsetSum _ (fun k _ => hik k), ?_, ?_⟩
  · unfold sourceWaldPartialSum
    rw [integral_finsetSum _ (fun k _ => hik k)]
    simp [(fun k => (hid k).integral_eq) ]
  · rw [lintegral_finsetSum _ (fun k _ => (hε k).eNorm)]
    have : ∀ k, (∫⁻ ω, ‖ε k ω‖ₑ ∂P) = ∫⁻ ω, ‖ε 0 ω‖ₑ ∂P := fun k =>
      ((hid k).comp (u := fun x : ℝ => ‖x‖ₑ) measurable_eNorm).lintegral_eq
    simp [this]

/-- Remark `waldfor` with its footnote (lines 1236–1246): if `T` is an `ℕ`-valued
variable independent of `(ε_n)`, `T ∈ L¹` and `ε_1 ∈ L¹` (identically distributed
summands), then `ε_1+⋯+ε_T ∈ L¹` and
`E(ε_1+⋯+ε_T) = ∑_n E((ε_1+⋯+ε_n)1_{T=n}) = ∑_n n E(ε_1) P(T=n) = E(T)E(ε_1)`;
moreover `E(ε_1+⋯+ε_T | T) = T E(ε_1)` a.s., so that
`E(ε_1+⋯+ε_T) = E(E(ε_1+⋯+ε_T | T)) = E(T)E(ε_1)`. -/
theorem source_wald_independent_sum (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k))
    (hid : ∀ k, IdentDistrib (ε k) (ε 0) P P) (hint : Integrable (ε 0) P)
    (T : Ω → ℕ) (hT : Measurable T) (hTint : Integrable (fun ω => (T ω : ℝ)) P)
    (hTε : IndepFun T (fun ω k => ε k ω) P) :
    Integrable (sourceWaldRandomSum ε T) P ∧
    (∫ ω, sourceWaldRandomSum ε T ω ∂P) =
      ∑' n : ℕ, ∫ ω, sourceWaldPartialSum ε n ω * (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) ω ∂P ∧
    (∀ n : ℕ, (∫ ω, sourceWaldPartialSum ε n ω * (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) ω ∂P) =
      n * (∫ ω, ε 0 ω ∂P) * P.real (T ⁻¹' {n})) ∧
    (∑' n : ℕ, n * (∫ ω, ε 0 ω ∂P) * P.real (T ⁻¹' {n})) =
      (∫ ω, (T ω : ℝ) ∂P) * ∫ ω, ε 0 ω ∂P ∧
    (∫ ω, sourceWaldRandomSum ε T ω ∂P) = (∫ ω, (T ω : ℝ) ∂P) * ∫ ω, ε 0 ω ∂P ∧
    P[sourceWaldRandomSum ε T | MeasurableSpace.comap T inferInstance] =ᵐ[P]
      (fun ω => (T ω : ℝ) * ∫ ω', ε 0 ω' ∂P) ∧
    (∫ ω, sourceWaldRandomSum ε T ω ∂P) =
      ∫ ω, P[sourceWaldRandomSum ε T | MeasurableSpace.comap T inferInstance] ω ∂P := by
  set m : ℝ := ∫ ω, ε 0 ω ∂P
  have hXm : Measurable (fun ω k => ε k ω) := measurable_pi_iff.mpr hε
  have hSTm := sourceWaldRandomSum_measurable ε hε T hT
  -- integrability through Tonelli
  have hlin : (∫⁻ ω, ‖sourceWaldRandomSum ε T ω‖ₑ ∂P) < ∞ := by
    have hle : ∀ ω, ‖sourceWaldRandomSum ε T ω‖ₑ ≤
        (fun n (x : ℕ → ℝ) => ∑ k ∈ Finset.range n, ‖x k‖ₑ) (T ω) (fun k => ε k ω) := by
      intro ω
      exact eNorm_sum_le (Finset.range (T ω)) (fun k => ε k ω)
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_indep_count_mixture P T hT _ hXm hTε _
      (fun n => Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).eNorm))]
    simp_rw [fun n => (sourceWaldPartialSum_moments P ε hε hid hint n).2.2]
    have hTlin : (∫⁻ ω, ‖(T ω : ℝ)‖ₑ ∂P) = ∑' n : ℕ, P (T ⁻¹' {n}) * n := by
      have := lintegral_indep_count_mixture P T hT (fun _ => (0 : ℕ)) measurable_const
        (indepFun_const_right T (0 : ℕ)) (fun n _ => ‖(n : ℝ)‖ₑ) (fun n => measurable_const)
      simp only [lintegral_const, measure_univ, mul_one] at this
      rw [this]; congr 1; funext n; simp
    have hfinT : (∫⁻ ω, ‖(T ω : ℝ)‖ₑ ∂P) < ∞ := hTint.2
    calc (∑' n : ℕ, P (T ⁻¹' {n}) * (n * ∫⁻ ω, ‖ε 0 ω‖ₑ ∂P))
        = (∑' n : ℕ, P (T ⁻¹' {n}) * n) * ∫⁻ ω, ‖ε 0 ω‖ₑ ∂P := by
          rw [← ENNReal.tsum_mul_right]; congr 1; funext n; ring
      _ < ∞ := ENNReal.mul_lt_top (hTlin ▸ hfinT) hint.2
  have hSTint : Integrable (sourceWaldRandomSum ε T) P :=
    ⟨hSTm.aestronglyMeasurable, hlin⟩
  -- the pieces
  have hpiece : ∀ n : ℕ, (∫ ω in T ⁻¹' {n}, sourceWaldRandomSum ε T ω ∂P) =
      n * m * P.real (T ⁻¹' {n}) := by
    intro n
    rw [setIntegral_congr_fun (hT (measurableSet_singleton n))
      (g := fun ω => (fun x : ℕ → ℝ => ∑ k ∈ Finset.range n, x k) (fun k => ε k ω))
      (fun ω hω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp [sourceWaldRandomSum, sourceWaldPartialSum, hω])]
    rw [setIntegral_count_indep P T hT _ hXm hTε _
      (Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)) n]
    have := (sourceWaldPartialSum_moments P ε hε hid hint n).2.1
    unfold sourceWaldPartialSum at this
    rw [this]; ring
  have hTpiece : ∀ n : ℕ, (∫ ω in T ⁻¹' {n}, (T ω : ℝ) * m ∂P) = n * m * P.real (T ⁻¹' {n}) := by
    intro n
    rw [setIntegral_congr_fun (hT (measurableSet_singleton n)) (g := fun _ => (n : ℝ) * m)
      (fun ω hω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω])]
    simp [setIntegral_const, smul_eq_mul]; ring
  have hTmint : Integrable (fun ω => (T ω : ℝ) * m) P := hTint.mul_const m
  have hsplitS := fun A => setIntegral_preimage_count_split P T hT _ hSTint A
  have hsplitT := fun A => setIntegral_preimage_count_split P T hT _ hTmint A
  have hEq : ∀ A : Set ℕ, (∫ ω in T ⁻¹' A, sourceWaldRandomSum ε T ω ∂P) =
      ∫ ω in T ⁻¹' A, (T ω : ℝ) * m ∂P := by
    intro A
    rw [hsplitS A, hsplitT A]
    simp_rw [hpiece, hTpiece]
  have hmean : (∫ ω, sourceWaldRandomSum ε T ω ∂P) = (∫ ω, (T ω : ℝ) ∂P) * m := by
    have := hEq Set.univ
    rw [Set.preimage_univ, setIntegral_univ, setIntegral_univ, integral_mul_const] at this
    exact this
  have hfoot1 : (∫ ω, sourceWaldRandomSum ε T ω ∂P) =
      ∑' n : ℕ, ∫ ω, sourceWaldPartialSum ε n ω * (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) ω ∂P := by
    have := hsplitS Set.univ
    rw [Set.preimage_univ, setIntegral_univ] at this
    rw [this]
    apply tsum_congr; intro n
    simp only [Set.indicator_univ, Pi.one_apply, one_mul]
    rw [← integral_indicator (hT (measurableSet_singleton n))]
    congr 1; funext ω
    by_cases h : T ω = n <;> simp [Set.indicator, h, sourceWaldRandomSum]
  have hfoot2 : ∀ n : ℕ, (∫ ω, sourceWaldPartialSum ε n ω *
      (T ⁻¹' {n}).indicator (fun _ => (1 : ℝ)) ω ∂P) = n * m * P.real (T ⁻¹' {n}) := by
    intro n
    rw [← hpiece n, ← integral_indicator (hT (measurableSet_singleton n))]
    congr 1; funext ω
    by_cases h : T ω = n <;> simp [Set.indicator, h, sourceWaldRandomSum]
  have hfoot3 : (∑' n : ℕ, n * m * P.real (T ⁻¹' {n})) = (∫ ω, (T ω : ℝ) ∂P) * m := by
    rw [← hmean, hfoot1]
    exact tsum_congr (fun n => (hfoot2 n).symm)
  have hmle : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hT.comap_le
  have hcond : P[sourceWaldRandomSum ε T | MeasurableSpace.comap T inferInstance] =ᵐ[P]
      (fun ω => (T ω : ℝ) * m) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmle hSTint
      (fun s _ _ => hTmint.integrableOn) ?_ ?_).symm
    · intro s hs _
      obtain ⟨A, -, rfl⟩ := hs
      exact (hEq A).symm
    · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ) * m)).comp
        (comap_measurable T)).aestronglyMeasurable
  exact ⟨hSTint, hfoot1, hfoot2, hfoot3, hmean, hcond, (integral_condExp hmle).symm⟩

/-- Lines 1247–1254: real compound Poisson process. `(Z_n)` is a real random walk
whose increments `ε_{n+1} = Z_{n+1} - Z_n` are identically distributed, integrable
and independent of `Z_0`; `N` is a `PPS(0,λ)` independent of `Z`. For `t ≥ 0` and
`x` with `P(Z_{N_0} = x) ≠ 0`, `Z_{N_t}` is integrable on `{Z_{N_0} = x}` and
`E(Z_{N_t} | Z_{N_0} = x) = x + E(ε_1+⋯+ε_{N_t}) = x + E(N_t)E(ε_1) = x + λtE(ε_1)`
(elementary conditional expectation `P(B)^{-1} ∫_B`), with `N_t ∼ Poi(λt)`. -/
theorem source_compound_poisson_mean (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hid : ∀ k, IdentDistrib (fun ω => Z (k + 1) ω - Z k ω) (fun ω => Z 1 ω - Z 0 ω) P P)
    (hint : Integrable (fun ω => Z 1 ω - Z 0 ω) P)
    (hZ0 : IndepFun (Z 0) (fun ω k => Z (k + 1) ω - Z k ω) P)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (hind : IndepFun (fun ω n => Z n ω) N P) (t : ℝ) (ht : 0 ≤ t) (x : ℝ)
    (hx : P {ω | Z (N ω 0) ω = x} ≠ 0) :
    HasLaw (fun ω => N ω t) (poissonMeasure ⟨rate * t, mul_nonneg hr.le ht⟩) P ∧
    IntegrableOn (fun ω => Z (N ω t) ω) {ω | Z (N ω 0) ω = x} P ∧
    (P.real {ω | Z (N ω 0) ω = x})⁻¹ * (∫ ω in {ω | Z (N ω 0) ω = x}, Z (N ω t) ω ∂P) =
      x + ∫ ω, sourceWaldRandomSum (fun k ω => Z (k + 1) ω - Z k ω) (fun ω => N ω t) ω ∂P ∧
    (∫ ω, sourceWaldRandomSum (fun k ω => Z (k + 1) ω - Z k ω) (fun ω => N ω t) ω ∂P) =
      (∫ ω, (N ω t : ℝ) ∂P) * ∫ ω, (Z 1 ω - Z 0 ω) ∂P ∧
    (∫ ω, (N ω t : ℝ) ∂P) = rate * t := by
  set ε : ℕ → Ω → ℝ := fun k ω => Z (k + 1) ω - Z k ω with hεdef
  have hε : ∀ k, Measurable (ε k) := fun k => (hZ (k + 1)).sub (hZ k)
  have hZm : Measurable (fun ω n => Z n ω) := measurable_pi_iff.mpr hZ
  have hεm : Measurable (fun ω k => ε k ω) := measurable_pi_iff.mpr hε
  have hεfun : Measurable (fun (z : ℕ → ℝ) (k : ℕ) => z (k + 1) - z k) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k))
  obtain ⟨hNlaw, hN0⟩ := source_pps_count_poisson_law P N rate hr hN t ht
  obtain ⟨M, hMm, hNM, hMlaw, hMind⟩ :=
    sourcePps_measurable_version P (fun ω n => Z n ω) N rate hr hN hind t ht
  set r : ℝ≥0 := ⟨rate * t, mul_nonneg hr.le ht⟩
  -- Poisson moments of M
  have hlawR : P.map (fun ω => (M ω : ℝ)) = realPoissonUnitLaw r := by
    rw [show (fun ω => (M ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ M from rfl,
      ← Measure.map_map (measurable_of_countable _) hMm, hMlaw.map_eq]
    rfl
  have hMRm : Measurable (fun ω => (M ω : ℝ)) := (measurable_of_countable _).comp hMm
  have hMint : Integrable (fun ω => (M ω : ℝ)) P := by
    have h := integrable_id_realPoissonUnitLaw r
    rw [← hlawR] at h
    exact (integrable_map_measure aestronglyMeasurable_id hMRm.aemeasurable).mp h
  have hMmean : (∫ ω, (M ω : ℝ) ∂P) = rate * t := by
    have h := integral_id_realPoissonUnitLaw r
    rw [← hlawR, integral_map (f := fun y : ℝ => y) hMRm.aemeasurable
      aestronglyMeasurable_id] at h
    exact h
  have hNmean : (∫ ω, (N ω t : ℝ) ∂P) = rate * t := by
    rw [← hMmean]
    exact integral_congr_ae (hNM.mono (fun ω h => by simp [h]))
  -- Wald for M
  have hMε : IndepFun M (fun ω k => ε k ω) P :=
    (hMind.comp (φ := fun z : ℕ → ℝ => fun k => z (k + 1) - z k) (ψ := id) hεfun measurable_id).symm
  have hW := source_wald_independent_sum P ε hε hid hint M hMm hMint hMε
  obtain ⟨hSint, -, -, hfoot3, hmean, -, -⟩ := hW
  have hSN : sourceWaldRandomSum ε (fun ω => N ω t) =ᵐ[P] sourceWaldRandomSum ε M :=
    hNM.mono (fun ω h => by simp [sourceWaldRandomSum, h])
  -- the conditioning event
  set B : Set Ω := {ω | Z (N ω 0) ω = x}
  set B' : Set Ω := Z 0 ⁻¹' {x}
  have hB'm : MeasurableSet B' := hZ 0 (measurableSet_singleton x)
  have hBB' : B =ᵐ[P] B' := by
    filter_upwards [hN0] with ω hω
    simp [B, B', hω]
  have htel : ∀ ω n, Z n ω = Z 0 ω + sourceWaldPartialSum ε n ω := by
    intro ω n
    induction n with
    | zero => simp [sourceWaldPartialSum]
    | succ n ih =>
      simp only [sourceWaldPartialSum, Finset.sum_range_succ, hεdef] at ih ⊢
      linarith
  have hon : ∀ᵐ ω ∂P, ω ∈ B' → Z (N ω t) ω = x + sourceWaldRandomSum ε M ω := by
    filter_upwards [hNM] with ω hM hB
    simp only [B', Set.mem_preimage, Set.mem_singleton_iff] at hB
    rw [hM, htel ω (M ω), hB]; rfl
  have hPB : P.real B = P.real B' := by
    simp only [measureReal_def]; rw [measure_congr hBB']
  have hrestr : P.restrict B = P.restrict B' := Measure.restrict_congr_set hBB'
  have hint1 : IntegrableOn (fun ω => x + sourceWaldRandomSum ε M ω) B' P :=
    ((integrable_const x).add hSint).integrableOn
  have heqon : (fun ω => Z (N ω t) ω) =ᵐ[P.restrict B'] (fun ω => x + sourceWaldRandomSum ε M ω) :=
    (ae_restrict_iff' hB'm).mpr hon
  have hIntOn : IntegrableOn (fun ω => Z (N ω t) ω) B P := by
    unfold IntegrableOn; rw [hrestr]; exact hint1.congr heqon.symm
  -- ∫_{B'} S_M = P(B') E(M) E(ε_1)
  set m : ℝ := ∫ ω, ε 0 ω ∂P
  have hpartial : ∀ n : ℕ, (∫ ω, B'.indicator (fun _ => (1 : ℝ)) ω * sourceWaldPartialSum ε n ω ∂P) =
      P.real B' * (n * m) := by
    intro n
    have hi : IndepFun (Z 0) (sourceWaldPartialSum ε n) P :=
      hZ0.comp (φ := id) (ψ := fun e : ℕ → ℝ => ∑ k ∈ Finset.range n, e k) measurable_id
        (Finset.measurable_sum _ (fun k _ => measurable_pi_apply k))
    have hi' : IndepFun (fun ω => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (Z 0 ω))
        (sourceWaldPartialSum ε n) P :=
      hi.comp (φ := fun y : ℝ => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) y) (ψ := id)
        (measurable_const.indicator (measurableSet_singleton x)) measurable_id
    have hfun : (fun ω => B'.indicator (fun _ => (1 : ℝ)) ω * sourceWaldPartialSum ε n ω) =
        fun ω => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (Z 0 ω) * sourceWaldPartialSum ε n ω := by
      funext ω; by_cases h : Z 0 ω = x <;> simp [B', Set.indicator, h]
    rw [hfun, hi'.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator (measurableSet_singleton x)).comp (hZ 0)).aestronglyMeasurable
      (sourceWaldPartialSum_measurable ε hε n).aestronglyMeasurable,
      (sourceWaldPartialSum_moments P ε hε hid hint n).2.1]
    congr 1
    rw [show (fun ω => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (Z 0 ω)) =
      B'.indicator (fun _ => (1 : ℝ)) from by
        funext ω; by_cases h : Z 0 ω = x <;> simp [B', Set.indicator, h]]
    simp [integral_indicator hB'm]
  have hfint : Integrable (fun ω => B'.indicator (fun _ => (1 : ℝ)) ω * sourceWaldRandomSum ε M ω) P := by
    refine (hSint.norm.mono' ?_ ?_)
    · exact ((measurable_const.indicator hB'm).mul
        (sourceWaldRandomSum_measurable ε hε M hMm)).aestronglyMeasurable
    · filter_upwards with ω
      by_cases h : ω ∈ B' <;> simp [Set.indicator, h]
  have hSB : (∫ ω in B', sourceWaldRandomSum ε M ω ∂P) = P.real B' * ((∫ ω, (M ω : ℝ) ∂P) * m) := by
    rw [← integral_indicator hB'm]
    have h1 : B'.indicator (sourceWaldRandomSum ε M) =
        fun ω => B'.indicator (fun _ => (1 : ℝ)) ω * sourceWaldRandomSum ε M ω := by
      funext ω; by_cases h : ω ∈ B' <;> simp [Set.indicator, h]
    rw [h1]
    have hsplit := setIntegral_preimage_count_split P M hMm _ hfint Set.univ
    rw [Set.preimage_univ, setIntegral_univ] at hsplit
    rw [hsplit, ← hfoot3, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [Set.indicator_univ, Pi.one_apply, one_mul]
    rw [setIntegral_congr_fun (hMm (measurableSet_singleton n))
      (g := fun ω => (fun z : ℕ → ℝ => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (z 0) *
        ∑ k ∈ Finset.range n, (z (k + 1) - z k)) (fun k => Z k ω))
      (fun ω hω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        by_cases h : Z 0 ω = x <;>
          simp [B', Set.indicator, h, hω, sourceWaldRandomSum, sourceWaldPartialSum, hεdef])]
    have hGm : Measurable (fun z : ℕ → ℝ => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (z 0) *
        ∑ k ∈ Finset.range n, (z (k + 1) - z k)) := by
      apply Measurable.mul
      · exact (measurable_const.indicator (measurableSet_singleton x)).comp (measurable_pi_apply 0)
      · exact Finset.measurable_sum (f := fun k (z : ℕ → ℝ) => z (k + 1) - z k) (Finset.range n)
          (fun k _ => by fun_prop)
    have hci := setIntegral_count_indep P M hMm (fun ω k => Z k ω) hZm hMind.symm _ hGm n
    rw [hci]
    have := hpartial n
    have hfun : (fun ω => B'.indicator (fun _ => (1 : ℝ)) ω * sourceWaldPartialSum ε n ω) =
        fun ω => (fun z : ℕ → ℝ => ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) (z 0) *
          ∑ k ∈ Finset.range n, (z (k + 1) - z k)) (fun k => Z k ω) := by
      funext ω; by_cases h : Z 0 ω = x <;> simp [B', Set.indicator, h, sourceWaldPartialSum, hεdef]
    rw [hfun] at this
    rw [this]; ring
  have hB'ne : P.real B' ≠ 0 := by
    rw [← hPB, measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top _ _⟩
  refine ⟨hNlaw, hIntOn, ?_, ?_, hNmean⟩
  · rw [hrestr, integral_congr_ae heqon, integral_add (integrable_const x).integrableOn hSint.integrableOn,
      setIntegral_const, hSB, integral_congr_ae hSN, hmean, hPB, smul_eq_mul]
    field_simp
  · rw [integral_congr_ae hSN, hmean]
    congr 1
    exact integral_congr_ae (hNM.mono (fun ω h => by simp [h])) |>.symm

/-- Lines 1255–1256, «la même méthode permet d'exprimer la fonction caractéristique
de `Z_{N_t}` en fonction de celle de `η`»: for a real compound Poisson process
with i.i.d. increments of law `η` (independent of the `PPS(0,λ)` `N`), the
characteristic function of `Z_{N_t} - Z_{N_0} = ε_1+⋯+ε_{N_t}` is
`ξ ↦ exp(λt(φ_η(ξ) - 1))`. -/
theorem source_compound_poisson_charFun (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hiε : iIndepFun (fun k ω => Z (k + 1) ω - Z k ω) P)
    (hid : ∀ k, IdentDistrib (fun ω => Z (k + 1) ω - Z k ω) (fun ω => Z 1 ω - Z 0 ω) P P)
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting P N rate)
    (hind : IndepFun (fun ω n => Z n ω) N P) (t : ℝ) (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (P.map (fun ω => Z (N ω t) ω - Z (N ω 0) ω)) ξ =
      Complex.exp (((rate * t : ℝ) : ℂ) *
        (charFun (P.map (fun ω => Z 1 ω - Z 0 ω)) ξ - 1)) := by
  set ε : ℕ → Ω → ℝ := fun k ω => Z (k + 1) ω - Z k ω with hεdef
  have hε : ∀ k, Measurable (ε k) := fun k => (hZ (k + 1)).sub (hZ k)
  have hεfun : Measurable (fun (z : ℕ → ℝ) (k : ℕ) => z (k + 1) - z k) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k))
  obtain ⟨-, hN0⟩ := source_pps_count_poisson_law P N rate hr hN t ht
  obtain ⟨M, hMm, hNM, hMlaw, hMind⟩ :=
    sourcePps_measurable_version P (fun ω n => Z n ω) N rate hr hN hind t ht
  have hMε : IndepFun M (fun ω k => ε k ω) P :=
    (hMind.comp (φ := fun z : ℕ → ℝ => fun k => z (k + 1) - z k) (ψ := id) hεfun measurable_id).symm
  have htel : ∀ ω n, Z n ω - Z 0 ω = ∑ k ∈ Finset.range n, ε k ω := by
    intro ω n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [hεdef]
  have hae : (fun ω => Z (N ω t) ω - Z (N ω 0) ω) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range (M ω), ε k ω := by
    filter_upwards [hN0, hNM] with ω h0 hM
    rw [h0, hM, htel]
  rw [Measure.map_congr hae]
  have h := insuranceCompoundPoisson_charFun P M hMm ⟨rate * t, mul_nonneg hr.le ht⟩ hMlaw
    ε hε hiε hid hMε ξ
  rw [h]
  rfl

end ProSto.Poisson
end
