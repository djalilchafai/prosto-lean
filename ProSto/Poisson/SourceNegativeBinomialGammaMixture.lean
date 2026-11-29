import ProSto.Poisson.SourceGeometricExponentialSum
import ProSto.Poisson.GeoExpSourceExponentialCharacteristic

/-! Source binding for `ch-poisson.tex`, lines 1398–1400: «si `Y` suit la loi
binomiale négative `Geo_{ℕ*}(p)^{*m}`, alors `X_1+⋯+X_Y` suit la loi Gamma
`Exp(pλ)^{*m}`» (same method as lemma `mix-gam-negbin`, through characteristic
functions/generating functions). Here `m ≥ 1`, `p ∈ (0,1]`, `(X_n)` i.i.d.
`Exp(λ)` and `Y` independent of `(X_n)`. The `m`-fold convolution powers are
`sourceNatConvPow ν (m-1)` on `ℕ` and `positiveConvolutionPower μ (m-1)` on `ℝ`;
the latter is identified with `Gamma(m, pλ)`. -/
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `(k+1)`-fold convolution power of a measure on `ℕ`. -/
def sourceNatConvPow (ν : Measure ℕ) : ℕ → Measure ℕ
  | 0 => ν
  | k + 1 => sourceNatConvPow ν k ∗ ν

theorem sourceNatConvPow_isProbability (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (sourceNatConvPow ν k) := by
  induction k with
  | zero => simpa [sourceNatConvPow]
  | succ k ih => simp only [sourceNatConvPow]; infer_instance

theorem integrable_pow_nat (μ : Measure ℕ) [IsFiniteMeasure μ] (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Integrable (fun n : ℕ => z ^ n) μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz))

/-- Generating functions multiply under convolution. -/
theorem integral_pow_sourceNatConvPow (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (z : ℂ) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    (∫ n, z ^ n ∂(sourceNatConvPow ν k)) = (∫ n, z ^ n ∂ν) ^ (k + 1) := by
  induction k with
  | zero => simp [sourceNatConvPow]
  | succ k ih =>
    have := sourceNatConvPow_isProbability ν k
    have := sourceNatConvPow_isProbability ν (k + 1)
    simp only [sourceNatConvPow] at this ⊢
    rw [integral_conv (integrable_pow_nat _ z hz)]
    simp_rw [pow_add, integral_const_mul]
    rw [integral_mul_const, ih]
    ring

/-- Complex mixing over an independent integer count. -/
theorem integral_indep_count_mixture_complex
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (Y : Ω → ℕ) (hY : Measurable Y)
    (hYX : IndepFun Y (fun ω i => X i ω) P)
    (F : ℕ → (ℕ → ℝ) → ℂ) (hF : ∀ n, Measurable (F n)) (C : ℝ)
    (hC : ∀ n x, ‖F n x‖ ≤ C) :
    (∫ ω, F (Y ω) (fun i => X i ω) ∂P) =
      ∑' n : ℕ, (P.real (Y ⁻¹' {n}) : ℂ) * ∫ ω, F n (fun i => X i ω) ∂P := by
  have hXm : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hFm : Measurable (fun q : ℕ × (ℕ → ℝ) => F q.1 q.2) :=
    measurable_from_prod_countable_right (fun n => hF n)
  have hfm : Measurable (fun ω => F (Y ω) (fun i => X i ω)) := hFm.comp (hY.prodMk hXm)
  have hfint : Integrable (fun ω => F (Y ω) (fun i => X i ω)) P :=
    Integrable.of_bound hfm.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun ω => hC _ _))
  have hU : (⋃ n : ℕ, Y ⁻¹' {n}) = Set.univ := by ext ω; simp
  have hsplit := integral_iUnion (μ := P) (f := fun ω => F (Y ω) (fun i => X i ω))
    (fun n => hY (measurableSet_singleton n))
    (fun i j hij => Set.disjoint_left.2 (fun ω hi hj => hij (hi.symm.trans hj)))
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
      fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℂ)) (Y ω) * F n (fun i => X i ω) := by
    funext ω; by_cases h : Y ω = n <;> simp [Set.indicator, h]
  rw [h2]
  have hind : IndepFun (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℂ)) (Y ω))
      (fun ω => F n (fun i => X i ω)) P :=
    hYX.comp (φ := fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℂ)) k)
      (measurable_of_countable _) (hF n)
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_of_countable (fun k : ℕ => ({n} : Set ℕ).indicator (fun _ => (1 : ℂ)) k)).comp
      hY).aestronglyMeasurable
    ((hF n).comp hXm).aestronglyMeasurable]
  congr 1
  have h3 : (fun ω => ({n} : Set ℕ).indicator (fun _ => (1 : ℂ)) (Y ω)) =
      (Y ⁻¹' {n}).indicator (fun _ => (1 : ℂ)) := by
    funext ω; by_cases h : Y ω = n <;> simp [Set.indicator, h]
  rw [h3, integral_indicator (hY (measurableSet_singleton n))]
  simp [measureReal_def]

/-- `E e^{iξ(X_1+⋯+X_n)} = φ_{X_1}(ξ)^n` for i.i.d. variables. -/
theorem integral_cexp_partial_sum_iid
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (μ : Measure ℝ) (hlaw : ∀ i, HasLaw (X i) μ P) (hind : iIndepFun X P)
    (ξ : ℝ) (n : ℕ) :
    (∫ ω, cexp (ξ * (∑ i ∈ Finset.range n, X i ω : ℝ) * I) ∂P) = charFun μ ξ ^ n := by
  have hfin : iIndepFun (fun (i : Fin n) ω => cexp (ξ * (X i.val ω : ℝ) * I)) P :=
    (hind.precomp Fin.val_injective).comp (fun _ x => cexp (ξ * (x : ℝ) * I))
      (fun _ => by fun_prop)
  have hprod : (fun ω => cexp (ξ * (∑ i ∈ Finset.range n, X i ω : ℝ) * I)) =
      fun ω => ∏ i : Fin n, cexp (ξ * (X i.val ω : ℝ) * I) := by
    funext ω
    rw [← Complex.exp_sum, Fin.sum_univ_eq_sum_range (fun i => (ξ : ℂ) * (X i ω : ℝ) * I)]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hprod, hfin.integral_fun_prod_eq_prod_integral
    (fun i => ((by fun_prop : Measurable (fun x : ℝ => cexp (ξ * (x : ℝ) * I))).comp
      (hX i.val)).aestronglyMeasurable)]
  have hsame (i : ℕ) : (∫ ω, cexp (ξ * (X i ω : ℝ) * I) ∂P) = charFun μ ξ := by
    have hc : AEStronglyMeasurable (fun x : ℝ => cexp (ξ * (x : ℝ) * I)) μ :=
      (by fun_prop : Continuous (fun x : ℝ => cexp (ξ * (x : ℝ) * I))).aestronglyMeasurable
    rw [charFun_apply_real]
    exact (hlaw i).integral_comp hc
  simp only [hsame, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Generating function of `Geo_{ℕ*}(p)` at `φ_{Exp(λ)}(ξ)`: it is `φ_{Exp(pλ)}(ξ)`. -/
theorem geometric_pgf_at_exp_charFun (p : unitInterval) (hp : p ≠ 0) (rate : ℝ) (hr : 0 < rate)
    (ξ : ℝ) :
    (∫ n, charFun (expMeasure rate) ξ ^ n ∂((geometricMeasure p).map Nat.succ)) =
      charFun (expMeasure ((p : ℝ) * rate)) ξ := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  set z := charFun (expMeasure rate) ξ with hzdef
  have := isProbabilityMeasure_expMeasure hr
  have hz : ‖z‖ ≤ 1 := norm_charFun_le_one ξ
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, integral_geometricMeasure hp]
  have hq : ‖((1 - p : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - (p : ℝ)) * ‖z‖ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left hz (by linarith)
      _ < 1 := by linarith
  have hsum := (hasSum_geometric_of_norm_lt_one hq).mul_left ((p : ℂ) * z)
  have hterm : (fun n : ℕ => ((1 - p : ℝ) ^ n * p) • z ^ (n + 1)) =
      fun n => (p : ℂ) * z * (((1 - p : ℝ) : ℂ) * z) ^ n := by
    funext n
    rw [Complex.real_smul, mul_pow, pow_succ]
    push_cast; ring
  simp only [Nat.succ_eq_add_one]
  rw [hterm, hsum.tsum_eq, hzdef, source_expMeasure_charFun rate hr ξ,
    source_expMeasure_charFun _ (mul_pos hp0 hr) ξ]
  have hden : (rate : ℂ) - ξ * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hden2 : ((p : ℝ) * rate : ℝ) - (ξ : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases this with h0 | h0
    · exact hp h0
    · linarith
  have h1 : (1 : ℂ) - ((1 - p : ℝ) : ℂ) * ((rate : ℂ) / ((rate : ℂ) - ξ * I)) =
      ((((p : ℝ) * rate : ℝ) : ℂ) - ξ * I) / ((rate : ℂ) - ξ * I) := by
    field_simp
    push_cast
    ring
  rw [h1]
  field_simp
  push_cast
  ring

/-- Lines 1398–1400: if `Y ∼ Geo_{ℕ*}(p)^{*m}` (negative binomial, `m ≥ 1`,
`p ∈ (0,1]`) is independent of the i.i.d. `Exp(λ)` sequence `(X_n)`, then
`X_1+⋯+X_Y ∼ Exp(pλ)^{*m} = Gamma(m, pλ)`. -/
theorem source_negative_binomial_gamma_mixture
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) (hind : iIndepFun X P)
    (Y : Ω → ℕ) (hY : Measurable Y) (p : unitInterval) (hp : p ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (hYlaw : HasLaw Y (sourceNatConvPow ((geometricMeasure p).map Nat.succ) (m - 1)) P)
    (hYX : IndepFun Y (fun ω i => X i ω) P) :
    HasLaw (sourceGeometricSelectedSum X Y)
        (positiveConvolutionPower (sourceExponentialProbabilityLaw ((p : ℝ) * rate)
          (mul_pos (lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))) hr)) (m - 1) :
          Measure ℝ) P ∧
      (positiveConvolutionPower (sourceExponentialProbabilityLaw ((p : ℝ) * rate)
          (mul_pos (lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))) hr)) (m - 1) :
          Measure ℝ) = gammaMeasure (m : ℝ) ((p : ℝ) * rate) := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hpr : 0 < (p : ℝ) * rate := mul_pos hp0 hr
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hYlaw ⊢
  have hSm := sourceGeometricSelectedSum_measurable X hX Y hY
  refine ⟨⟨hSm.aemeasurable, ?_⟩, ?_⟩
  · apply Measure.ext_of_charFun
    funext ξ
    rw [positiveConvolutionPower_charFun]
    change charFun (P.map (sourceGeometricSelectedSum X Y)) ξ = charFun (expMeasure _) ξ ^ (k + 1)
    rw [charFun_apply_real, integral_map hSm.aemeasurable
      (by fun_prop : Continuous (fun x : ℝ => cexp (ξ * x * I))).aestronglyMeasurable]
    set z := charFun (expMeasure rate) ξ with hzdef
    have := isProbabilityMeasure_expMeasure hr
    have hz : ‖z‖ ≤ 1 := norm_charFun_le_one ξ
    let F : ℕ → (ℕ → ℝ) → ℂ := fun n x => cexp (ξ * (∑ i ∈ Finset.range n, x i : ℝ) * I)
    have hF : ∀ n, Measurable (F n) := fun n => by
      simp only [F]
      have : Measurable (fun x : ℕ → ℝ => ∑ i ∈ Finset.range n, x i) :=
        Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
      fun_prop
    have hFb : ∀ n x, ‖F n x‖ ≤ 1 := fun n x => by
      simp only [F]
      rw [Complex.norm_exp]
      simp
    have hmix := integral_indep_count_mixture_complex P X hX Y hY hYX F hF 1 hFb
    change (∫ ω, F (Y ω) (fun i => X i ω) ∂P) = _
    rw [hmix]
    simp_rw [F, integral_cexp_partial_sum_iid P X hX (expMeasure rate) hlaw hind ξ]
    have := sourceNatConvPow_isProbability ((geometricMeasure p).map Nat.succ) k
    have hcount := integral_countable (μ := P.map Y)
      (integrable_pow_nat (P.map Y) z hz)
    rw [hYlaw.map_eq] at hcount
    rw [← geometric_pgf_at_exp_charFun p hp rate hr ξ, ← integral_pow_sourceNatConvPow _ z hz k,
      hcount]
    apply tsum_congr
    intro n
    rw [← hYlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply hY (measurableSet_singleton n), Complex.real_smul]
  · rw [geoexp_gamma_convolution_power _ hpr k]
    push_cast; rfl

end ProSto.Poisson
end
