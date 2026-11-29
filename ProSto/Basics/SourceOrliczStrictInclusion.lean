import ProSto.Basics.SourceUniformIntegrabilityCriteria

/-!
# Archived comment, ch-rappels.tex lines 701–703

```
% Soit $L^\varphi$ les v.a. $X$ sur $(\Omega,\mathcal{A},\mathbb{P})$ telles
% que $\varphi(|X|)\in L^1=L^1((\Omega,\mathcal{A},\mathbb{P}),\mathbb{R})$.
% On a $L^\varphi\subsetneq L^1$.
```

Here `φ ∈ Φ` (line 697: increasing, `φ(x)/x → ∞`).

* The inclusion `L^φ ⊂ L¹` holds on every probability space (monotonicity of
  `φ` is not even needed): `source_Lphi_subset_L1`.
* The strictness `L^φ ≠ L¹` is FALSE in general: on the one-point probability
  space every real variable lies in `L^φ`, for every `φ`
  (`source_Lphi_eq_L1_counterexample`).
* Corrected companion: strictness holds as soon as `Ω` carries a sequence of
  pairwise disjoint events of positive probability (e.g. any atomless space):
  for every `φ` with `φ(x)/x → ∞` there is a measurable `X ∈ L¹` with
  `E φ(|X|) = +∞` (`source_Lphi_ssubset_L1_of_disjoint_events`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
noncomputable section
namespace ProSto.Basics

/-- `L^φ ⊂ L¹`: if `φ(x)/x → ∞` and `E φ(|X|) < ∞` then `X ∈ L¹`. -/
theorem source_Lphi_subset_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto (fun x => φ x / x) atTop atTop)
    (X : Ω → ℝ) (hX : AEMeasurable X P) (h : ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P < ∞) :
    Integrable X P := by
  obtain ⟨R, hR⟩ := source_moment_le_add_potential P φ hφ
  exact ⟨hX.aestronglyMeasurable,
    (hR X).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, h⟩)⟩

/-- Literal `φ ∈ Φ` form of the inclusion. -/
theorem source_Lphi_subset_L1_phiClass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (φ : ℝ≥0 → ℝ≥0) (hφ : SourcePhiClass φ)
    (X : Ω → ℝ) (hX : AEMeasurable X P) (h : ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P < ∞) :
    Integrable X P :=
  source_Lphi_subset_L1 P φ hφ.2 X hX h

/-- Counterexample to the literal strictness `L^φ ⊊ L¹`: on the one-point
probability space `(Unit, δ_())`, for every `φ : ℝ₊ → ℝ₊` (in particular every
`φ ∈ Φ`), every real variable is in `L¹` and in `L^φ`, so `L^φ = L¹`. -/
theorem source_Lphi_eq_L1_counterexample (φ : ℝ≥0 → ℝ≥0) (X : Unit → ℝ) :
    Integrable X (Measure.dirac ()) ∧ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂(Measure.dirac ()) < ∞ := by
  refine ⟨Integrable.of_finite, ?_⟩
  rw [lintegral_dirac]
  exact ENNReal.coe_lt_top

/-- The class `Φ` is nonempty (e.g. `x ↦ x²`), so the counterexample applies
to an actual member of `Φ`. -/
theorem source_sq_mem_phiClass : SourcePhiClass (fun x : ℝ≥0 => x ^ 2) := by
  refine ⟨fun x y hxy => pow_le_pow_left₀ x.2 hxy 2, ?_⟩
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [sq]

/-- Corrected companion: if there are pairwise disjoint events `A n` of
positive probability, then for every `φ` with `φ(x)/x → ∞` (in particular
`φ ∈ Φ`) there is a measurable `X ∈ L¹` with `E φ(|X|) = +∞`, i.e.
`L^φ ⊊ L¹`. -/
theorem source_Lphi_ssubset_L1_of_disjoint_events {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hpos : ∀ n, 0 < P (A n))
    (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto (fun x => φ x / x) atTop atTop) :
    ∃ X : Ω → ℝ, Measurable X ∧ Integrable X P ∧ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P = ∞ := by
  classical
  -- probabilities `q n = P(A n) > 0`, tending to `0`
  let q : ℕ → ℝ≥0 := fun n => (P (A n)).toNNReal
  have hqcoe : ∀ n, (q n : ℝ≥0∞) = P (A n) := fun n => ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hqpos : ∀ n, 0 < q n := fun n =>
    ENNReal.toNNReal_pos (hpos n).ne' (measure_ne_top _ _)
  have hsum : ∑' n, P (A n) ≠ ∞ := by
    rw [← measure_iUnion hdisj hA]; exact measure_ne_top _ _
  have hq0 : Tendsto q atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum)
    exact this
  -- thresholds `M k` with `x ≤ 2^{-k} φ(x)` for `x ≥ M k`
  have hc : ∀ k : ℕ, 0 < (2⁻¹ : ℝ≥0) ^ k := fun k => pow_pos (by norm_num) k
  choose M hM using fun k : ℕ =>
    (quantitative_superlinear_iff_ratio_tendsto φ).2 hφ ((2⁻¹ : ℝ≥0) ^ k) (hc k)
  -- a strictly increasing selection `n k` with `q (n k) ≤ 2^{-k}/(M k + 1)`
  have hev : ∀ k, ∀ᶠ m in atTop, q m ≤ (2⁻¹ : ℝ≥0) ^ k / (M k + 1) := fun k =>
    hq0.eventually (ge_mem_nhds (div_pos (hc k) (by positivity)))
  obtain ⟨n, hnmono, hn⟩ := extraction_forall_of_eventually hev
  have hninj : Function.Injective n := hnmono.injective
  -- values `a k = 2^{-k} / q (n k)`
  let a : ℕ → ℝ≥0 := fun k => (2⁻¹ : ℝ≥0) ^ k / q (n k)
  have haq : ∀ k, a k * q (n k) = (2⁻¹ : ℝ≥0) ^ k := fun k =>
    div_mul_cancel₀ _ (hqpos (n k)).ne'
  have haM : ∀ k, M k ≤ a k := by
    intro k
    have h1 : q (n k) * (M k + 1) ≤ (2⁻¹ : ℝ≥0) ^ k :=
      (le_div_iff₀ (by positivity)).1 (hn k)
    have h2 : M k + 1 ≤ a k := (le_div_iff₀ (hqpos (n k))).2 (by rw [mul_comm]; exact h1)
    exact le_self_add.trans h2
  have hφa : ∀ k, 1 ≤ φ (a k) * q (n k) := by
    intro k
    have h := hM k (a k) (haM k)
    have h' : a k * q (n k) ≤ (2⁻¹ : ℝ≥0) ^ k * (φ (a k) * q (n k)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h zero_le
    rw [haq] at h'
    exact le_of_mul_le_mul_left (by simpa using h') (hc k)
  -- the variable `X = Σ_k a_k 1_{A (n k)}`
  let S : (ℕ → ℝ≥0∞) → Ω → ℝ≥0∞ := fun F ω => ∑' k, (A (n k)).indicator (fun _ => F k) ω
  have hS_mem : ∀ F k ω, ω ∈ A (n k) → S F ω = F k := by
    intro F k ω hω
    refine (tsum_eq_single k fun j hj => ?_).trans (Set.indicator_of_mem hω _)
    have : ω ∉ A (n j) := fun hω' =>
      Set.disjoint_left.1 (hdisj (hninj.ne hj)) hω' hω
    exact Set.indicator_of_notMem this _
  have hS_not : ∀ F ω, (∀ k, ω ∉ A (n k)) → S F ω = 0 := by
    intro F ω hω
    simp [S, Set.indicator_of_notMem (hω _)]
  have hS_meas : ∀ F, Measurable (S F) := fun F =>
    Measurable.tsum fun k => measurable_const.indicator (hA (n k))
  let X : Ω → ℝ := fun ω => (S (fun k => (a k : ℝ≥0∞)) ω).toReal
  have hXmeas : Measurable X := (hS_meas _).ennreal_toReal
  have hXnorm : ∀ ω, ‖X ω‖ₑ = S (fun k => (a k : ℝ≥0∞)) ω := by
    intro ω
    by_cases h : ∃ k, ω ∈ A (n k)
    · obtain ⟨k, hk⟩ := h
      simp only [X, hS_mem _ k ω hk, ENNReal.coe_toReal, Real.enorm_eq_ofReal_abs,
        NNReal.abs_eq, ENNReal.ofReal_coe_nnreal]
    · push Not at h
      simp [X, hS_not _ ω h]
  have hXphi : ∀ ω, S (fun k => (φ (a k) : ℝ≥0∞)) ω ≤ (φ ‖X ω‖₊ : ℝ≥0∞) := by
    intro ω
    by_cases h : ∃ k, ω ∈ A (n k)
    · obtain ⟨k, hk⟩ := h
      have hX : ‖X ω‖₊ = a k := by
        apply NNReal.eq
        simp [X, hS_mem _ k ω hk]
      rw [hS_mem _ k ω hk, hX]
    · push Not at h
      rw [hS_not _ ω h]; exact bot_le
  have hlint : ∀ F, ∫⁻ ω, S F ω ∂P = ∑' k, F k * P (A (n k)) := by
    intro F
    rw [lintegral_tsum fun k => (measurable_const.indicator (hA (n k))).aemeasurable]
    exact tsum_congr fun k => lintegral_indicator_const (hA (n k)) _
  refine ⟨X, hXmeas, ⟨hXmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · -- `E|X| = Σ 2^{-k} < ∞`
    change ∫⁻ ω, ‖X ω‖ₑ ∂P < ∞
    simp_rw [hXnorm]
    rw [hlint]
    have : ∀ k, (a k : ℝ≥0∞) * P (A (n k)) = (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      rw [← hqcoe, ← ENNReal.coe_mul, haq]; simp [ENNReal.inv_pow]
    simp_rw [this, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (by simp)
  · -- `E φ(|X|) ≥ Σ φ(a_k) P(A (n k)) ≥ Σ 1 = ∞`
    refine top_le_iff.1 ?_
    calc (∞ : ℝ≥0∞) = ∑' _k : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' k, (φ (a k) : ℝ≥0∞) * P (A (n k)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [← hqcoe, ← ENNReal.coe_mul]; exact_mod_cast hφa k
      _ = ∫⁻ ω, S (fun k => (φ (a k) : ℝ≥0∞)) ω ∂P := (hlint _).symm
      _ ≤ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P := lintegral_mono hXphi

/-- The geometric law on `ℕ`, `P{m} = 2^{-(m+1)}`. -/
def sourceGeomLaw : Measure ℕ := Measure.sum fun m => ((2⁻¹ : ℝ≥0∞) ^ (m + 1)) • Measure.dirac m

theorem sourceGeomLaw_singleton (n : ℕ) : sourceGeomLaw {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [sourceGeomLaw, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n fun m hm => ?_).trans ?_
  · simp [Measure.dirac_apply', hm]
  · simp

instance : IsProbabilityMeasure sourceGeomLaw := by
  constructor
  rw [sourceGeomLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa using source_geometric_sum

/-- Satisfiability of the corrected hypothesis: on the geometric law on `ℕ`,
`L^φ ⊊ L¹` for every `φ ∈ Φ`. -/
theorem source_Lphi_ssubset_L1_geometric (φ : ℝ≥0 → ℝ≥0) (hφ : SourcePhiClass φ) :
    ∃ X : ℕ → ℝ, Measurable X ∧ Integrable X sourceGeomLaw ∧
      ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂sourceGeomLaw = ∞ :=
  source_Lphi_ssubset_L1_of_disjoint_events sourceGeomLaw (fun n => {n})
    (fun n => measurableSet_singleton n)
    (fun i j hij => Set.disjoint_singleton.2 hij)
    (fun n => by rw [sourceGeomLaw_singleton]; exact pos_iff_ne_zero.2 (by simp)) φ hφ.2

end ProSto.Basics
