import ProSto.Martingales.SourceDoobMaximalStatement
import Mathlib.Probability.Distributions.Geometric

/-!
# Optimality of the constant `p/(p-1)` in Doob's maximal inequality

Source: `ch-martingales.tex`, lines 1526–1527:
“Il est possible d'établir que la constante `p/(p-1)` est optimale, et que la
valeur optimale est infinie si `p=1`.”

For every real `p > 1` and every constant `0 ≤ C < p/(p-1)` we build a
nonnegative martingale (hence a positive submartingale) `X` and a horizon `n`
with `E(X_n^p) < ∞` and `E(max_{0≤k≤n} X_k^p) > C^p E(X_n^p)`
(`source_doob_sharp_constant_counterexample`). Together with the bound of
theorem `doobmaxineq` (`source_doob_maximal_finite_moments`) this shows that
`p/(p-1)` is the least admissible constant (`source_doob_constant_optimal`).
The `p = 1` half is `source_doob_no_finite_L1_constant`
(`ProSto/Martingales/SourceDoobMaximalStatement.lean`), re-exported here.

Construction. The probability space is `ℕ` with the geometric law
`P(τ = m) = q^m (1-q)`, `0<q<1`, and `τ = id`; the filtration is
`ℱ_k = σ(min τ k)`. For `0<γ<1` with `p(1-γ)<1` put `r = q^{γ-1} > 1` and
`b = (1-q^γ)/(1-q) ∈ (0,1]`, so that `(1-q) b + q r = 1`. The process
`X_k = r^k` on `{τ ≥ k}` and `X_k = b r^τ` on `{τ < k}` is a martingale,
`max_{k≤n} X_k = r^{min τ n}`, and as `q → 1` and `n → ∞` the ratio
`‖max_{k≤n} X_k‖_p / ‖X_n‖_p` approaches `1/b → 1/γ`, which can be taken
arbitrarily close to `p/(p-1)`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The geometric law on `ℕ` with failure probability `q` (`P(m) = q^m (1-q)`). -/
noncomputable def sharpGeomLaw (q : ℝ) : Measure ℕ :=
  if h : 0 < q ∧ q < 1 then
    geometricMeasure (⟨1 - q, by linarith [h.2], by linarith [h.1]⟩ : unitInterval)
  else Measure.dirac 0

instance (q : ℝ) : IsProbabilityMeasure (sharpGeomLaw q) := by
  unfold sharpGeomLaw; split_ifs <;> infer_instance

private theorem integral_sharpGeomLaw (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (c : ℕ → ℝ) (d : ℝ) :
    ∫ ω, (if ω < n then c ω else d) ∂(sharpGeomLaw q) =
      (∑ ω ∈ Finset.range n, q ^ ω * (1 - q) * c ω) + q ^ n * d := by
  have hp : (⟨1 - q, by linarith, by linarith⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp at this; linarith
  rw [sharpGeomLaw, dite_eq_left ⟨hq0, hq1⟩, integral_geometricMeasure hp]
  simp only [smul_eq_mul, sub_sub_cancel]
  set F : ℕ → ℝ := fun ω => q ^ ω * (1 - q) * (if ω < n then c ω else d) with hF
  have htail : (fun i => F (i + n)) = fun i => (q ^ n * (1 - q) * d) * q ^ i := by
    funext i; simp only [hF, show ¬ (i + n < n) by omega, ite_false]; ring
  have hsum : Summable F := by
    rw [← summable_nat_add_iff n, htail]
    exact (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  rw [← hsum.sum_add_tsum_nat_add n, htail, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
  congr 1
  · refine Finset.sum_congr rfl fun ω hω => ?_
    simp [hF, Finset.mem_range.mp hω]
  · have hne : (1 - q) ≠ 0 := by linarith
    field_simp

private theorem integrable_sharpGeomLaw (q : ℝ) (f : ℕ → ℝ) (M : ℝ) (h : ∀ ω, |f ω| ≤ M) :
    Integrable f (sharpGeomLaw q) :=
  Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable M
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using h ω)

/-- The filtration `ℱ_k = σ(min τ k)` on `ℕ` (`τ = id`). -/
def sharpFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq k := MeasurableSpace.comap (fun ω : ℕ => min ω k) inferInstance
  mono' i j hij := by
    refine Measurable.comap_le ?_
    have : (fun ω : ℕ => min ω i) = (fun m : ℕ => min m i) ∘ (fun ω => min ω j) := by
      funext ω; simp only [Function.comp, min_assoc, min_eq_right hij]
    rw [this]
    exact (Measurable.of_discrete).comp (comap_measurable _)
  le' k := Measurable.comap_le Measurable.of_discrete

/-- The extremal process: `X_k = b r^τ` on `{τ < k}` and `X_k = r^k` on `{τ ≥ k}`. -/
noncomputable def sharpX (b r : ℝ) (k ω : ℕ) : ℝ := if ω < k then b * r ^ ω else r ^ k

private theorem sharpX_bound (b r : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 1 ≤ r) (k ω : ℕ) :
    0 ≤ sharpX b r k ω ∧ sharpX b r k ω ≤ r ^ k := by
  unfold sharpX
  split_ifs with h
  · refine ⟨mul_nonneg hb0 (pow_nonneg (by linarith) _), ?_⟩
    calc b * r ^ ω ≤ 1 * r ^ ω := mul_le_mul_of_nonneg_right hb1 (pow_nonneg (by linarith) _)
      _ = r ^ ω := one_mul _
      _ ≤ r ^ k := pow_le_pow_right₀ hr h.le
  · exact ⟨pow_nonneg (by linarith) _, le_rfl⟩

private theorem sharpX_martingale (q b r : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 1 ≤ r) (hrel : (1 - q) * b + q * r = 1) :
    Martingale (sharpX b r) sharpFiltration (sharpGeomLaw q) := by
  classical
  have hint : ∀ k, Integrable (sharpX b r k) (sharpGeomLaw q) := fun k =>
    integrable_sharpGeomLaw q _ (r ^ k) fun ω => by
      have h := sharpX_bound b r hb0 hb1 hr k ω
      rw [abs_of_nonneg h.1]; exact h.2
  have hadp : StronglyAdapted sharpFiltration (sharpX b r) := by
    intro k
    have : sharpX b r k = (fun m : ℕ => if m < k then b * r ^ m else r ^ k) ∘
        (fun ω : ℕ => min ω k) := by
      funext ω
      simp only [sharpX, Function.comp]
      by_cases h : ω < k
      · rw [min_eq_left h.le]
      · rw [min_eq_right (not_lt.mp h)]; simp [h]
    rw [this]
    exact ((Measurable.of_discrete).comp (comap_measurable _)).stronglyMeasurable
  refine martingale_of_setIntegral_eq_succ hadp hint fun k s hs => ?_
  obtain ⟨T, -, rfl⟩ := hs
  have hms : MeasurableSet ((fun ω : ℕ => min ω k) ⁻¹' T) := MeasurableSet.of_discrete
  rw [← integral_indicator hms, ← integral_indicator hms]
  refine (sub_eq_zero.mp ?_).symm
  rw [← integral_sub ((hint _).indicator hms) ((hint _).indicator hms)]
  set c : ℕ → ℝ := fun ω => if ω < k then 0 else (if k ∈ T then (b - 1) * r ^ k else 0)
  set d : ℝ := if k ∈ T then r ^ (k + 1) - r ^ k else 0
  have hpt : (fun ω => ((fun ω : ℕ => min ω k) ⁻¹' T).indicator (sharpX b r (k + 1)) ω -
      ((fun ω : ℕ => min ω k) ⁻¹' T).indicator (sharpX b r k) ω) =
      fun ω => if ω < k + 1 then c ω else d := by
    funext ω
    simp only [Set.indicator, Set.mem_preimage, sharpX, c, d]
    rcases lt_trichotomy ω k with h | rfl | h
    · rw [min_eq_left h.le]
      simp [h, show ω < k + 1 by omega]
    · simp only [min_self, lt_irrefl, ite_false, show ω < ω + 1 by omega, ite_true]
      split_ifs <;> ring
    · rw [min_eq_right h.le]
      simp only [show ¬ ω < k + 1 by omega, show ¬ ω < k by omega, ite_false]
      split_ifs <;> ring
  rw [hpt, integral_sharpGeomLaw q hq0 hq1, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun ω hω => by simp [c, Finset.mem_range.mp hω])]
  simp only [c, d, lt_irrefl, ite_false, zero_add]
  split_ifs
  · rw [pow_succ, pow_succ]
    linear_combination (q ^ k * r ^ k) * hrel
  · ring

private theorem sharpX_sup_rpow (b r : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 1 ≤ r)
    (p : ℝ) (hp : 0 ≤ p) (n ω : ℕ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p) = (r ^ (min ω n)) ^ p := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Real.rpow_le_rpow (sharpX_bound b r hb0 hb1 hr k ω).1 ?_ hp
    unfold sharpX
    split_ifs with h
    · rw [min_eq_left (by omega : ω ≤ n)]
      calc b * r ^ ω ≤ 1 * r ^ ω := mul_le_mul_of_nonneg_right hb1 (pow_nonneg (by linarith) _)
        _ = r ^ ω := one_mul _
    · exact pow_le_pow_right₀ hr (le_min (not_lt.mp h) hk')
  · refine Finset.le_sup'_of_le _ (b := min ω n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))) (le_of_eq ?_)
    unfold sharpX
    rw [ite_eq_right (not_lt.mpr (min_le_left _ _))]

private theorem pow_rpow_comm_aux (r p : ℝ) (hr : 0 ≤ r) (j : ℕ) : (r ^ j) ^ p = (r ^ p) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul hr, mul_comm]

/-- Lines 1526–1527, the case `p > 1`: no constant `C < p/(p-1)` can replace
`p/(p-1)` in Doob's maximal inequality. For every `0 ≤ C < p/(p-1)` there is a
nonnegative martingale `X` on a probability space and a horizon `n` with
`E(X_n^p) < ∞` and `C^p E(X_n^p) < E(max_{0≤k≤n} X_k^p)`. -/
theorem source_doob_sharp_constant_counterexample (p : ℝ) (hp : 1 < p) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C < p / (p - 1)) :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ inferInstance)
      (X : ℕ → ℕ → ℝ) (n : ℕ),
      Martingale X ℱ μ ∧ Submartingale X ℱ μ ∧ (∀ k ω, 0 ≤ X k ω) ∧
      (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) < ∞ ∧
      ENNReal.ofReal (C ^ p) * (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) <
        ∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => X k ω ^ p)) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- choose `c'` with `max C 1 < c' < p/(p-1)`, and `γ = 1/c'`
  have h1 : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
  obtain ⟨c', hc'1, hc'2⟩ := exists_between (max_lt hC h1)
  have hc'C : C < c' := lt_of_le_of_lt (le_max_left _ _) hc'1
  have hc'one : 1 < c' := lt_of_le_of_lt (le_max_right _ _) hc'1
  set γ : ℝ := 1 / c' with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; exact hc'one
  have hγp : 0 < 1 + (γ - 1) * p := by
    have : c' * (p - 1) < p := (lt_div_iff₀ hp1).mp hc'2
    have hc'0 : 0 < c' := by linarith
    have : (1 - γ) * p < 1 := by
      rw [hγ, one_sub_div hc'0.ne', div_mul_eq_mul_div, div_lt_one hc'0]; nlinarith
    linarith
  -- limit of `(1 - q^γ)/(1 - q)` as `q → 1⁻`
  have hder : HasDerivAt (fun x : ℝ => x ^ γ) γ 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := γ) (Or.inl one_ne_zero)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsLT_le_nhdsNE (1 : ℝ))
  have hlim : Tendsto (fun q : ℝ => (1 - q) / (1 - q ^ γ)) (𝓝[<] 1) (𝓝 (1 / γ)) := by
    have := hslope.inv₀ hγ0.ne'
    refine (this.congr' ?_).trans (by rw [one_div])
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq : q < 1 := hq
    simp only [slope_def_field, Real.one_rpow]
    rw [inv_div, show (1 - q) = -(q - 1) by ring, show (1 - q ^ γ) = -(q ^ γ - 1) by ring,
      neg_div_neg_eq]
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), C < (1 - q) / (1 - q ^ γ) ∧ 0 < q := by
    refine (hlim.eventually (lt_mem_nhds (by rw [hγ, one_div_one_div]; exact hc'C))).and ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun q hq => hq.1
  obtain ⟨q, ⟨hratio, hq0⟩, hq1⟩ := (hev.and self_mem_nhdsWithin).exists
  have hq1 : q < 1 := hq1
  -- parameters
  set r : ℝ := q ^ (γ - 1) with hr
  set b : ℝ := (1 - q ^ γ) / (1 - q) with hb
  have hqγ : q ^ γ < 1 := Real.rpow_lt_one hq0.le hq1 hγ0
  have hr1 : 1 ≤ r := (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq0 hq1 (by linarith)).le
  have hb0 : 0 < b := div_pos (by linarith) (by linarith)
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one (by linarith)]
    have : q ^ (1 : ℝ) ≤ q ^ γ := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hγ1.le
    rw [Real.rpow_one] at this; linarith
  have hqr : q * r = q ^ γ := by
    rw [hr, ← Real.rpow_one_add' hq0.le (by linarith)]; congr 1; ring
  have hrel : (1 - q) * b + q * r = 1 := by
    rw [hqr, hb, mul_div_cancel₀ _ (by linarith : (1 - q) ≠ 0)]; ring
  have hCb : C * b < 1 := by
    have h := hratio
    rw [lt_div_iff₀ (by linarith : 0 < 1 - q ^ γ)] at h
    rw [hb, mul_div_assoc', div_lt_one (by linarith)]; exact h
  have hCbp : (C * b) ^ p < 1 := Real.rpow_lt_one (mul_nonneg hC0 hb0.le) hCb hp0
  set ρ : ℝ := q * r ^ p with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)
  have hρ1 : ρ < 1 := by
    have : ρ = q ^ (1 + (γ - 1) * p) := by
      rw [hρ, hr, ← Real.rpow_mul hq0.le, Real.rpow_one_add' hq0.le (by linarith)]
    rw [this]; exact Real.rpow_lt_one hq0.le hq1 hγp
  -- the horizon
  set ε : ℝ := (1 - q) * (1 - (C * b) ^ p) / (C ^ p + 1) with hε
  have hCp0 : 0 ≤ C ^ p := Real.rpow_nonneg hC0 _
  have hε0 : 0 < ε := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε0 hρ1
  set n := m + 1 with hn
  have hρn : ρ ^ n < ε := lt_of_le_of_lt
    (by rw [hn, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 _) hρ1.le) hm
  -- moments
  have hpow : ∀ j : ℕ, (r ^ j) ^ p = (r ^ p) ^ j := fun j =>
    pow_rpow_comm_aux r p (by linarith) j
  set S : ℝ := ∑ ω ∈ Finset.range n, q ^ ω * (1 - q) * (r ^ ω) ^ p with hS
  have hS1 : 1 - q ≤ S := by
    have := Finset.single_le_sum (f := fun ω => q ^ ω * (1 - q) * (r ^ ω) ^ p)
      (fun ω _ => mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) (by linarith))
        (Real.rpow_nonneg (pow_nonneg (by linarith) _) _))
      (Finset.mem_range.mpr (by omega : 0 < n))
    simpa using this
  have hXn : (fun ω => sharpX b r n ω ^ p) =
      fun ω => if ω < n then b ^ p * (r ^ ω) ^ p else (r ^ n) ^ p := by
    funext ω; unfold sharpX
    split_ifs
    · exact Real.mul_rpow hb0.le (pow_nonneg (by linarith) _)
    · rfl
  have hMn : (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p)) =
      fun ω => if ω < n then (r ^ ω) ^ p else (r ^ n) ^ p := by
    funext ω
    rw [sharpX_sup_rpow b r hb0.le hb1 hr1 p hp0.le]
    split_ifs with h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (not_lt.mp h)]
  have hIX : ∫ ω, sharpX b r n ω ^ p ∂(sharpGeomLaw q) = b ^ p * S + ρ ^ n := by
    rw [hXn, integral_sharpGeomLaw q hq0 hq1, hS, Finset.mul_sum, hpow, hρ, mul_pow]
    congr 1; exact Finset.sum_congr rfl fun ω _ => by ring
  have hIM : ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p) ∂(sharpGeomLaw q) = S + ρ ^ n := by
    rw [hMn, integral_sharpGeomLaw q hq0 hq1, hpow, hρ, mul_pow]
  have hXnn : ∀ ω, 0 ≤ sharpX b r n ω ^ p := fun ω =>
    Real.rpow_nonneg (sharpX_bound b r hb0.le hb1 hr1 n ω).1 _
  have hXle : ∀ ω, sharpX b r n ω ^ p ≤ (r ^ n) ^ p := fun ω =>
    Real.rpow_le_rpow (sharpX_bound b r hb0.le hb1 hr1 n ω).1
      (sharpX_bound b r hb0.le hb1 hr1 n ω).2 hp0.le
  have hMnn : ∀ ω, 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p) := fun ω => by
    rw [sharpX_sup_rpow b r hb0.le hb1 hr1 p hp0.le]
    exact Real.rpow_nonneg (pow_nonneg (by linarith) _) _
  have hMle : ∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p) ≤ (r ^ n) ^ p := fun ω => by
    rw [sharpX_sup_rpow b r hb0.le hb1 hr1 p hp0.le]
    exact Real.rpow_le_rpow (pow_nonneg (by linarith) _)
      (pow_le_pow_right₀ hr1 (min_le_right _ _)) hp0.le
  have hiX := integrable_sharpGeomLaw q (fun ω => sharpX b r n ω ^ p) _ fun ω => by
    rw [abs_of_nonneg (hXnn ω)]; exact hXle ω
  have hiM := integrable_sharpGeomLaw q (fun ω => (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => sharpX b r k ω ^ p)) _ fun ω => by
    rw [abs_of_nonneg (hMnn ω)]; exact hMle ω
  have hLX : (∫⁻ ω, ENNReal.ofReal (sharpX b r n ω ^ p) ∂(sharpGeomLaw q)) =
      ENNReal.ofReal (b ^ p * S + ρ ^ n) := by
    rw [← hIX, ofReal_integral_eq_lintegral_ofReal hiX (ae_of_all _ hXnn)]
  have hLM : (∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => sharpX b r k ω ^ p)) ∂(sharpGeomLaw q)) = ENNReal.ofReal (S + ρ ^ n) := by
    rw [← hIM, ofReal_integral_eq_lintegral_ofReal hiM (ae_of_all _ hMnn)]
  have hmart := sharpX_martingale q b r hq0 hq1 hb0.le hb1 hr1 hrel
  refine ⟨sharpGeomLaw q, inferInstance, sharpFiltration, sharpX b r, n, hmart,
    hmart.submartingale, fun k ω => (sharpX_bound b r hb0.le hb1 hr1 k ω).1, ?_, ?_⟩
  · rw [hLX]; exact ENNReal.ofReal_lt_top
  · rw [hLX, hLM, ← ENNReal.ofReal_mul hCp0]
    have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb0.le _
    have hρn0 : 0 ≤ ρ ^ n := pow_nonneg hρ0 _
    have hS0 : 0 ≤ S := le_trans (by linarith) hS1
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    have hCbp' : C ^ p * b ^ p = (C * b) ^ p := (Real.mul_rpow hC0 hb0.le).symm
    have hkey : C ^ p * ρ ^ n < (1 - q) * (1 - (C * b) ^ p) := by
      calc C ^ p * ρ ^ n ≤ (C ^ p + 1) * ρ ^ n := by nlinarith
        _ < (C ^ p + 1) * ε := by apply mul_lt_mul_of_pos_left hρn; linarith
        _ = (1 - q) * (1 - (C * b) ^ p) := by rw [hε]; field_simp
    have h2 : (1 - q) * (1 - (C * b) ^ p) ≤ S * (1 - (C * b) ^ p) :=
      mul_le_mul_of_nonneg_right hS1 (by linarith)
    nlinarith

/-- Lines 1526–1527: the constant `p/(p-1)` of Doob's maximal inequality is
optimal for every real `p>1`: it is the least `C ≥ 0` such that
`E(max_{0≤k≤n} X_k^p) ≤ C^p E(X_n^p)` (in `[0,∞]`) for every positive
submartingale `X` on every probability space and every `n`. -/
theorem source_doob_constant_optimal (p : ℝ) (hp : 1 < p) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
        [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
        Submartingale X ℱ μ → (∀ n, 0 ≤ᵐ[μ] X n) → ∀ n : ℕ,
        (∫⁻ ω, ENNReal.ofReal ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => X k ω ^ p)) ∂μ) ≤
          ENNReal.ofReal (C ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ}
      (p / (p - 1)) := by
  refine ⟨⟨div_nonneg (by linarith) (by linarith), fun Ω mΩ μ _ ℱ X hX hnn n =>
    (source_doob_maximal_finite_moments μ ℱ X hX hnn n p hp).2⟩, ?_⟩
  rintro C ⟨hC0, hC⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨μ, hμ, ℱ, X, n, -, hsub, hnn, -, hstrict⟩ :=
    source_doob_sharp_constant_counterexample p hp C hC0 hlt
  have := hC ℕ inferInstance μ ℱ X hsub (fun k => ae_of_all _ (hnn k)) n
  exact absurd (lt_of_lt_of_le hstrict this) (lt_irrefl _)

/-- Lines 1526–1527, the case `p = 1` (re-export of the accepted endpoint
`source_doob_no_finite_L1_constant`): no finite constant works. -/
theorem source_doob_no_finite_constant_p_one :
    ∃ (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P) (F : Filtration ℕ inferInstance)
      (X : ℕ → (ℕ → Fin 2) → ℝ), Martingale X F P ∧ Submartingale X F P ∧
      (∀ n, 0 ≤ᵐ[P] X n) ∧ (∀ n, (∫ ω, X n ω ∂P) = 1) ∧
      (∀ n, Integrable (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω)) P) ∧
      (∀ n : ℕ, (n : ℝ) / 2 ≤ ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) ∧
      Tendsto (fun n => ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) atTop atTop ∧
      ∀ C : ℝ, ¬ ∀ n, (∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => X k ω) ∂P) ≤ C * ∫ ω, X n ω ∂P :=
  source_doob_no_finite_L1_constant

end ProSto.Martingales
