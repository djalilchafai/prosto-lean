import ProSto.Martingales.SourcePartiel2526LogUIMartingale
import Mathlib.NumberTheory.Harmonic.Bounds

/-! partiel-prosto-2025-2026.tex, exercise "Une caractérisation d'une uniforme
intégrabilité logarithmique" (lines 245–298), part 2 (lines 279–295), the main
equivalence (lines 248–254), and the solution of part 2 (lines 690–735).

Same conventions as `SourcePartiel2526LogUIMartingale` (Lean `Z j` = source `Z_{j+1}`;
`logUISupZ Z = sup_{n≥1} |Z_n|/n ∈ [0,∞]`).  The function
`p(x) = Σ_{n≥1} P(|Z_1| ≥ n x)` is `logUIp μ Z x` (a real series, shown summable for `x > 0`). -/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProSto.Martingales
noncomputable section

/-- Source `p(x) = Σ_{n≥1} P(|Z_1| ≥ n x)`. -/
def logUIp {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, μ.real {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|}

/-! ### Layer-cake formulas in `[0,∞]` -/

section LayerCake

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `∫_{(C,∞)} P(g ≥ x) dx = E((g - C)^+)` for a measurable real `g`. -/
theorem partiel2526_lintegral_Ioi_meas_le [SFinite μ] {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) :
    ∫⁻ x in Ioi C, μ {ω | x ≤ g ω} = ∫⁻ ω, ENNReal.ofReal (g ω - C) ∂μ := by
  let K : Ω → ℝ → ℝ≥0∞ := fun ω x => if x ≤ g ω then 1 else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_snd (hg.comp measurable_fst))
      measurable_const measurable_const
  have h1 : ∀ x, μ {ω | x ≤ g ω} = ∫⁻ ω, K ω x ∂μ := fun x => by
    rw [← lintegral_indicator_one (measurableSet_le measurable_const hg)]
    exact lintegral_congr fun ω => by simp [K, Set.indicator]
  have h2 : ∀ ω, ∫⁻ x in Ioi C, K ω x = ENNReal.ofReal (g ω - C) := fun ω => by
    have : (fun x => K ω x) = (Iic (g ω)).indicator 1 := by
      funext x; simp [K, Set.indicator]
    rw [this, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Set.Iic_inter_Ioi, Real.volume_Ioc]
  simp_rw [h1]
  rw [← lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi C)) hK.aemeasurable]
  exact lintegral_congr h2

/-- Layer-cake formula for a `[0,∞]`-valued measurable function:
`E(f) = ∫_0^∞ P(f ≥ x) dx`. -/
theorem partiel2526_lintegral_eq_meas_le_ennreal [SFinite μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ x in Ioi 0, μ {ω | ENNReal.ofReal x ≤ f ω} := by
  let K : Ω → ℝ → ℝ≥0∞ := fun ω x => if ENNReal.ofReal x ≤ f ω then 1 else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
      (hf.comp measurable_fst)) measurable_const measurable_const
  have h1 : ∀ x, μ {ω | ENNReal.ofReal x ≤ f ω} = ∫⁻ ω, K ω x ∂μ := fun x => by
    rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]
    exact lintegral_congr fun ω => by simp [K, Set.indicator]
  have h2 : ∀ ω, ∫⁻ x in Ioi 0, K ω x = f ω := fun ω => by
    have hset : MeasurableSet {x : ℝ | ENNReal.ofReal x ≤ f ω} :=
      measurableSet_le ENNReal.measurable_ofReal measurable_const
    have : (fun x => K ω x) = {x : ℝ | ENNReal.ofReal x ≤ f ω}.indicator 1 := by
      funext x; simp [K, Set.indicator]
    rw [this, lintegral_indicator_one hset, Measure.restrict_apply hset]
    by_cases htop : f ω = ∞
    · have : {x : ℝ | ENNReal.ofReal x ≤ f ω} ∩ Ioi 0 = Ioi 0 := by
        ext x; simp [htop]
      rw [this, Real.volume_Ioi, htop]
    · have : {x : ℝ | ENNReal.ofReal x ≤ f ω} ∩ Ioi 0 = Ioc 0 (f ω).toReal := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨h, hx⟩; exact ⟨hx, (ENNReal.ofReal_le_iff_le_toReal htop).1 h⟩
        · rintro ⟨hx, h⟩; exact ⟨(ENNReal.ofReal_le_iff_le_toReal htop).2 h, hx⟩
      rw [this, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal htop]
  simp_rw [h1]
  rw [← lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi 0)) hK.aemeasurable]
  exact (lintegral_congr h2).symm

end LayerCake

/-! ### Counting lemma -/

theorem partiel2526_count_le {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (N : ℕ) :
    ∑ n ∈ Finset.range N, (if ((n : ℝ) + 1) * x ≤ a then (1 : ℝ) else 0) ≤ a / x := by
  rw [Finset.sum_boole]
  have hsub : (Finset.range N).filter (fun n : ℕ => ((n : ℝ) + 1) * x ≤ a) ⊆
      Finset.range ⌊a / x⌋₊ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    have h1 : ((n : ℝ) + 1) ≤ a / x := by rw [le_div_iff₀ hx]; exact hn.2
    have h2 : n + 1 ≤ ⌊a / x⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    omega
  calc (((Finset.range N).filter (fun n : ℕ => ((n : ℝ) + 1) * x ≤ a)).card : ℝ)
      ≤ (Finset.range ⌊a / x⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
    _ = ⌊a / x⌋₊ := by simp
    _ ≤ a / x := Nat.floor_le (div_nonneg ha hx.le)

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → ℝ}

theorem logUISupZ_measurable (hm : ∀ k, Measurable (Z k)) : Measurable (logUISupZ Z) :=
  Measurable.iSup fun n => ENNReal.measurable_ofReal.comp ((hm n).abs.div_const _)

omit [IsProbabilityMeasure μ] in
/-- `Σ_{n≥1} P(|Z_1| ≥ nx) = E Σ_{n≥1} 1_{n ≤ |Z_1|/x}` (in `[0,∞]`) and
`≤ E(|Z_1|)/x`, for `x > 0`. -/
theorem logUI_tsum_meas (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} =
      ∫⁻ ω, ∑' n : ℕ, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator 1 ω ∂μ ∧
    ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} ≤ ENNReal.ofReal ((∫ ω, |Z 0 ω| ∂μ) / x) := by
  have hset : ∀ n : ℕ, {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} = {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x} :=
    fun n => by ext ω; simp only [mem_ofPred_eq]; rw [le_div_iff₀ hx]
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x} := fun n =>
    measurableSet_le measurable_const ((hm 0).abs.div_const x)
  have heq : ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} =
      ∫⁻ ω, ∑' n : ℕ, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator 1 ω ∂μ := by
    rw [lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable]
    congr 1; funext n
    rw [hset n, lintegral_indicator_one (hmeas n)]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpt : ∀ ω, ∑' n : ℕ, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator (1 : Ω → ℝ≥0∞) ω ≤
      ENNReal.ofReal (|Z 0 ω| / x) := fun ω => by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have : ∑ n ∈ Finset.range N, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator (1 : Ω → ℝ≥0∞) ω =
        ENNReal.ofReal (∑ n ∈ Finset.range N,
          (if ((n : ℝ) + 1) * x ≤ |Z 0 ω| then (1 : ℝ) else 0)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hiff : ((n : ℝ) + 1) ≤ |Z 0 ω| / x ↔ ((n : ℝ) + 1) * x ≤ |Z 0 ω| := le_div_iff₀ hx
      by_cases h : ((n : ℝ) + 1) * x ≤ |Z 0 ω| <;> simp [Set.indicator, h, hiff]
    rw [this]
    exact ENNReal.ofReal_le_ofReal (partiel2526_count_le hx (abs_nonneg _) N)
  calc ∫⁻ ω, ∑' n : ℕ, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator 1 ω ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| / x) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((∫ ω, |Z 0 ω| ∂μ) / x) := by
      rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((hint 0).abs.div_const x)
        (ae_of_all _ fun ω => div_nonneg (abs_nonneg _) hx.le)]

/-- For `x > 0` the series `p(x)` converges, `ofReal (p x) = Σ_{n≥1} P(|Z_1| ≥ nx)`, and
`0 ≤ p(x) ≤ E|Z_1|/x`. -/
theorem logUIp_spec (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => μ.real {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|}) ∧
    ENNReal.ofReal (logUIp μ Z x) = ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} ∧
    0 ≤ logUIp μ Z x ∧ logUIp μ Z x ≤ (∫ ω, |Z 0 ω| ∂μ) / x := by
  obtain ⟨_, hle⟩ := logUI_tsum_meas hm hint hx
  have hfin : ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsum := ENNReal.summable_toReal hfin
  have hp : logUIp μ Z x = (∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|}).toReal := by
    rw [ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _]; rfl
  have hnn : 0 ≤ logUIp μ Z x := by rw [hp]; exact ENNReal.toReal_nonneg
  refine ⟨hsum, by rw [hp, ENNReal.ofReal_toReal hfin], hnn, ?_⟩
  rw [hp]
  have hI : 0 ≤ (∫ ω, |Z 0 ω| ∂μ) / x := div_nonneg (integral_nonneg fun ω => abs_nonneg _) hx.le
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hle |>.trans
    (ENNReal.toReal_ofReal hI).le

/-- `P(sup_{n≥1}|Z_n|/n < x) ≤ e^{-p(x)}` for `x > 0` (independence, identical distribution,
and `1 - q ≤ e^{-q}`). -/
theorem logUI_meas_sup_lt_le (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) {x : ℝ} (hx : 0 < x) :
    μ {ω | logUISupZ Z ω < ENNReal.ofReal x} ≤ ENNReal.ofReal (Real.exp (- logUIp μ Z x)) := by
  obtain ⟨hsum, -, -, -⟩ := logUIp_spec hm hint hx
  set q : ℕ → ℝ := fun n => μ.real {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|}
  have hB : ∀ n : ℕ, MeasurableSet {y : ℝ | |y| < ((n : ℝ) + 1) * x} := fun n =>
    measurableSet_lt measurable_abs measurable_const
  -- finite-horizon bound
  have hfin : ∀ N, μ.real {ω | logUISupZ Z ω < ENNReal.ofReal x} ≤
      Real.exp (- ∑ n ∈ Finset.range N, q n) := by
    intro N
    have hsubset : {ω | logUISupZ Z ω < ENNReal.ofReal x} ⊆
        ⋂ n ∈ Finset.range N, Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x} := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
      intro n _
      have h1 : ENNReal.ofReal (|Z n ω| / ((n + 1 : ℕ) : ℝ)) < ENNReal.ofReal x :=
        lt_of_le_of_lt (le_iSup (fun n : ℕ => ENNReal.ofReal (|Z n ω| / ((n + 1 : ℕ) : ℝ))) n) hω
      rw [ENNReal.ofReal_lt_ofReal_iff hx] at h1
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos] at h1
      push_cast at h1; linarith
    have hprod : μ (⋂ n ∈ Finset.range N, Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) =
        ∏ n ∈ Finset.range N, μ (Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) :=
      hi.meas_biInter fun n _ => ⟨_, hB n, rfl⟩
    have hterm : ∀ n : ℕ, μ.real (Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) = 1 - q n := by
      intro n
      have h1 : μ (Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) =
          μ (Z 0 ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) := (heq n 0).measure_mem_eq (hB n)
      have h2 : Z 0 ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x} =
          {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|}ᶜ := by
        ext ω; simp
      rw [measureReal_def, h1, h2, ← measureReal_def,
        probReal_compl_eq_one_sub (measurableSet_le measurable_const (hm 0).abs)]
    calc μ.real {ω | logUISupZ Z ω < ENNReal.ofReal x}
        ≤ μ.real (⋂ n ∈ Finset.range N, Z n ⁻¹' {y : ℝ | |y| < ((n : ℝ) + 1) * x}) :=
          measureReal_mono hsubset
      _ = ∏ n ∈ Finset.range N, (1 - q n) := by
          rw [measureReal_def, hprod, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun n _ => by rw [← measureReal_def, hterm]
      _ ≤ ∏ n ∈ Finset.range N, Real.exp (- q n) := by
          refine Finset.prod_le_prod₀ (fun n _ => ?_) (fun n _ => ?_)
          · have : q n ≤ 1 := measureReal_le_one
            linarith
          · have := Real.add_one_le_exp (- q n); linarith
      _ = Real.exp (- ∑ n ∈ Finset.range N, q n) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hlim : Tendsto (fun N => Real.exp (- ∑ n ∈ Finset.range N, q n)) atTop
      (𝓝 (Real.exp (- logUIp μ Z x))) :=
    (Real.continuous_exp.tendsto _).comp (hsum.hasSum.tendsto_sum_nat.neg)
  have hreal := ge_of_tendsto' hlim hfin
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Question 2(a) (lines 281–283) and solution (lines 692–705) -/

/-- Lines 692–698: `E(sup_{n≥1}|Z_n|/n) = ∫_0^∞ P(sup_{n≥1}|Z_n|/n ≥ x) dx
 = ∫_0^∞ (1 - P(sup_{n≥1}|Z_n|/n < x)) dx` (in `[0,∞]`). -/
theorem source_partiel2526_logui_q2a_layer (hm : ∀ k, Measurable (Z k)) :
    ∫⁻ ω, logUISupZ Z ω ∂μ = ∫⁻ x in Ioi 0, μ {ω | ENNReal.ofReal x ≤ logUISupZ Z ω} ∧
    ∫⁻ x in Ioi 0, μ {ω | ENNReal.ofReal x ≤ logUISupZ Z ω} =
      ∫⁻ x in Ioi 0, (1 - μ {ω | logUISupZ Z ω < ENNReal.ofReal x}) := by
  have hS := logUISupZ_measurable hm
  refine ⟨partiel2526_lintegral_eq_meas_le_ennreal hS, lintegral_congr fun x => ?_⟩
  have hs : MeasurableSet {ω | logUISupZ Z ω < ENNReal.ofReal x} :=
    measurableSet_lt hS measurable_const
  rw [← prob_compl_eq_one_sub hs]
  congr 1; ext ω; simp

/-- Lines 699–703: by the i.i.d. property, with `∏_{n≥1}` the (decreasing) limit of the partial
products, `P(|Z_n|/n < x for all n ≥ 1) = ∏_{n≥1} P(|Z_1|/n < x)` for every `x`, and
`E(sup_{n≥1}|Z_n|/n) = ∫_0^∞ (1 - ∏_{n≥1} P(|Z_1|/n < x)) dx` (in `[0,∞]`; the event
`{sup < x}` and `{|Z_n|/n < x ∀ n}` have the same probability for Lebesgue-a.e. `x`). -/
theorem source_partiel2526_logui_q2a_product (hm : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∀ x : ℝ, Tendsto (fun N => ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x}) atTop
      (𝓝 (⨅ N, ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x}))) ∧
    (∀ x : ℝ, μ {ω | ∀ n : ℕ, |Z n ω| / ((n : ℝ) + 1) < x} =
      ⨅ N, ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x}) ∧
    ∫⁻ ω, logUISupZ Z ω ∂μ =
      ∫⁻ x in Ioi 0, (1 - ⨅ N, ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x}) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hanti : ∀ x : ℝ, Antitone fun N =>
      ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x} := by
    intro x
    refine antitone_nat_of_succ_le fun N => ?_
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right' prob_le_one
  have hB : ∀ (x : ℝ) (n : ℕ), MeasurableSet {y : ℝ | |y| / ((n : ℝ) + 1) < x} := fun x n =>
    measurableSet_lt (measurable_abs.div_const _) measurable_const
  have hprod : ∀ x : ℝ, μ {ω | ∀ n : ℕ, |Z n ω| / ((n : ℝ) + 1) < x} =
      ⨅ N, ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x} := by
    intro x
    let B : ℕ → Set Ω := fun N => ⋂ n ∈ Finset.range N, Z n ⁻¹' {y : ℝ | |y| / ((n : ℝ) + 1) < x}
    have hA : {ω | ∀ n : ℕ, |Z n ω| / ((n : ℝ) + 1) < x} = ⋂ N, B N := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Finset.mem_range, B]
      exact ⟨fun h N n _ => h n, fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩
    have hBanti : Antitone B := by
      intro N N' hNN ω hω
      simp only [mem_iInter, Finset.mem_range, B] at hω ⊢
      exact fun n hn => hω n (lt_of_lt_of_le hn hNN)
    have hBmeas : ∀ N, MeasurableSet (B N) := fun N =>
      Finset.measurableSet_biInter _ fun n _ => (hm n) (hB x n)
    have hBval : ∀ N, μ (B N) = ∏ n ∈ Finset.range N, μ {ω | |Z 0 ω| / ((n : ℝ) + 1) < x} := by
      intro N
      rw [hi.meas_biInter fun n _ => ⟨_, hB x n, rfl⟩]
      exact Finset.prod_congr rfl fun n _ => (heq n 0).measure_mem_eq (hB x n)
    rw [hA, hBanti.measure_iInter (fun N => (hBmeas N).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    simp_rw [hBval]
  refine ⟨fun x => tendsto_atTop_iInf (hanti x), hprod, ?_⟩
  have hS := logUISupZ_measurable hm
  obtain ⟨h1, h2⟩ := source_partiel2526_logui_q2a_layer (μ := μ) hm
  rw [h1, h2]
  -- a.e. equality of `P(sup < x)` and `P(∀ n, |Z_n|/n < x)`
  have hcount := Measure.countable_meas_level_set_pos (μ := μ) hS
  have hnull : (volume.restrict (Ioi (0 : ℝ)))
      {x : ℝ | 0 < μ {ω | logUISupZ Z ω = ENNReal.ofReal x}} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine measure_mono_null (t := ENNReal.toReal '' {t | 0 < μ {ω | logUISupZ Z ω = t}})
      ?_ ((hcount.image _).measure_zero _)
    rintro x ⟨hx, hx0⟩
    exact ⟨ENNReal.ofReal x, hx, ENNReal.toReal_ofReal (le_of_lt hx0)⟩
  have hae := measure_eq_zero_iff_ae_notMem.1 hnull
  refine lintegral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  simp only [not_lt, nonpos_iff_eq_zero] at hx
  rw [← hprod x]
  congr 1
  have hsub1 : {ω | logUISupZ Z ω < ENNReal.ofReal x} ⊆
      {ω | ∀ n : ℕ, |Z n ω| / ((n : ℝ) + 1) < x} := by
    intro ω hω n
    have h1 : ENNReal.ofReal (|Z n ω| / ((n + 1 : ℕ) : ℝ)) < ENNReal.ofReal x :=
      lt_of_le_of_lt (le_iSup (fun n : ℕ => ENNReal.ofReal (|Z n ω| / ((n + 1 : ℕ) : ℝ))) n) hω
    rw [ENNReal.ofReal_lt_ofReal_iff (mem_Ioi.1 hx0)] at h1
    push_cast at h1; exact h1
  have hsub2 : {ω | ∀ n : ℕ, |Z n ω| / ((n : ℝ) + 1) < x} ⊆
      {ω | logUISupZ Z ω ≤ ENNReal.ofReal x} := by
    intro ω hω
    refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    have := (hω n).le; push_cast; exact this
  have hle_eq : μ {ω | logUISupZ Z ω ≤ ENNReal.ofReal x} =
      μ {ω | logUISupZ Z ω < ENNReal.ofReal x} := by
    have hunion : {ω | logUISupZ Z ω ≤ ENNReal.ofReal x} =
        {ω | logUISupZ Z ω < ENNReal.ofReal x} ∪ {ω | logUISupZ Z ω = ENNReal.ofReal x} := by
      ext ω; simp [le_iff_lt_or_eq]
    rw [hunion]
    refine le_antisymm ((measure_union_le _ _).trans (by rw [hx, add_zero]))
      (measure_mono subset_union_left)
  exact le_antisymm (measure_mono hsub1) ((measure_mono hsub2).trans hle_eq.le)

/-- Line 704: the convexity inequality `1 - p ≤ e^{-p}`. -/
theorem source_partiel2526_logui_convexity (y : ℝ) : 1 - y ≤ Real.exp (-y) := by
  have := Real.add_one_le_exp (-y); linarith

/-- Lines 281–283 and 704–705: `E(sup_{n≥1}|Z_n|/n) ≥ ∫_0^∞ (1 - e^{-p(x)}) dx` with
`p(x) = Σ_{n≥1} P(|Z_1| ≥ nx)` (summable for every `x > 0`; expectations in `[0,∞]`). -/
theorem source_partiel2526_logui_q2a (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∀ x : ℝ, 0 < x → Summable (fun n : ℕ => μ.real {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|})) ∧
    ∫⁻ x in Ioi 0, ENNReal.ofReal (1 - Real.exp (- logUIp μ Z x)) ≤ ∫⁻ ω, logUISupZ Z ω ∂μ := by
  refine ⟨fun x hx => (logUIp_spec hm hint hx).1, ?_⟩
  obtain ⟨h1, h2⟩ := source_partiel2526_logui_q2a_layer (μ := μ) hm
  rw [h1, h2]
  refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
  have hb := logUI_meas_sup_lt_le hm hint hi heq (mem_Ioi.1 hx)
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hb 1

/-! ### Question 2(b) (lines 284–290) and solution (lines 706–717) -/

/-- Line 285: `1 - e^{-y} ≥ y/2` for `0 ≤ y ≤ 1` (in particular for `y > 0` small). -/
theorem source_partiel2526_logui_one_sub_exp {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have h1 : 1 + y ≤ Real.exp y := by have := Real.add_one_le_exp y; linarith
  have h2 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : y / 2 ≤ 1 - 1 / (1 + y) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have : 1 - 1 / (1 + y) = y / (1 + y) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Line 284 and lines 706–708: `p(x) = E Σ_{n≥1} 1_{n ≤ |Z_1|/x} ≤ E(|Z_1|/x) → 0` as
`x → ∞`. -/
theorem source_partiel2526_logui_p_limit (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) :
    (∀ x : ℝ, 0 < x → ENNReal.ofReal (logUIp μ Z x) =
        ∫⁻ ω, ∑' n : ℕ, {ω | ((n : ℝ) + 1) ≤ |Z 0 ω| / x}.indicator 1 ω ∂μ) ∧
    (∀ x : ℝ, 0 < x → logUIp μ Z x ≤ ∫ ω, |Z 0 ω| / x ∂μ) ∧
    Tendsto (logUIp μ Z) atTop (𝓝 0) := by
  refine ⟨fun x hx => by rw [(logUIp_spec hm hint hx).2.1, (logUI_tsum_meas hm hint hx).1],
    fun x hx => by rw [integral_div]; exact (logUIp_spec hm hint hx).2.2.2, ?_⟩
  have hup : Tendsto (fun x : ℝ => (∫ ω, |Z 0 ω| ∂μ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using (logUIp_spec hm hint hx).2.2.1
  · filter_upwards [eventually_gt_atTop 0] with x hx using (logUIp_spec hm hint hx).2.2.2

omit [IsProbabilityMeasure μ] in
/-- `x ↦ P(|Z_1| ≥ (n+1)x)` is antitone, hence measurable. -/
theorem logUI_tail_measurable (n : ℕ) :
    Measurable fun x : ℝ => μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} := by
  refine Antitone.measurable fun a b hab => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have : ((n : ℝ) + 1) * a ≤ ((n : ℝ) + 1) * b := by
    apply mul_le_mul_of_nonneg_left hab; positivity
  linarith

/-- `∫_C^∞ p(x) dx = E Σ_{n≥1} 1_{|Z_1| ≥ nC} (|Z_1|/n - C)` (in `[0,∞]`), `C ≥ 0`. -/
theorem logUI_lintegral_p (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ x in Ioi C, ENNReal.ofReal (logUIp μ Z x) =
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
        (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ := by
  have h1 : ∫⁻ x in Ioi C, ENNReal.ofReal (logUIp μ Z x) =
      ∫⁻ x in Ioi C, ∑' n : ℕ, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx =>
      (logUIp_spec hm hint (lt_of_le_of_lt hC hx)).2.1
  rw [h1, lintegral_tsum fun n => (logUI_tail_measurable n).aemeasurable]
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have h2 : ∀ n : ℕ, ∫⁻ x in Ioi C, μ {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} =
      ∫⁻ ω, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
        (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ := by
    intro n
    have hs : ∀ x, {ω | ((n : ℝ) + 1) * x ≤ |Z 0 ω|} = {ω | x ≤ |Z 0 ω| / ((n : ℝ) + 1)} :=
      fun x => by ext ω; simp only [mem_ofPred_eq]; rw [le_div_iff₀ (hpos n), mul_comm]
    simp_rw [hs]
    rw [partiel2526_lintegral_Ioi_meas_le ((hm 0).abs.div_const _) C]
    refine lintegral_congr fun ω => ?_
    by_cases h : C ≤ |Z 0 ω| / ((n : ℝ) + 1)
    · simp [Set.indicator, h]
    · have : |Z 0 ω| / ((n : ℝ) + 1) - C ≤ 0 := by linarith [not_le.1 h]
      simp [Set.indicator, h, ENNReal.ofReal_of_nonpos this]
  simp_rw [h2]
  exact (lintegral_tsum fun n => ((((hm 0).abs.div_const _).sub_const C).indicator
    (measurableSet_le measurable_const (hm 0).abs)).ennreal_ofReal.aemeasurable).symm

/-- Lines 284–290 and 706–717: `p(x) → 0`; there is `C₀ > 0` such that for every `x ≥ C₀`,
`1 - e^{-p(x)} ≥ p(x)/2`, and for every constant `C ≥ C₀`,
`E(sup_{n≥1}|Z_n|/n) ≥ ∫_C^∞ (1 - e^{-p(x)}) dx ≥ ½ ∫_C^∞ p(x) dx
 = ½ E(Σ_{n≥1} 1_{|Z_1|≥nC}(|Z_1|/n - C))` (expectations in `[0,∞]`). -/
theorem source_partiel2526_logui_q2b (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    Tendsto (logUIp μ Z) atTop (𝓝 0) ∧
    ∃ C₀ : ℝ, 0 < C₀ ∧ (∀ x, C₀ ≤ x → logUIp μ Z x / 2 ≤ 1 - Real.exp (- logUIp μ Z x)) ∧
      ∀ C, C₀ ≤ C →
        ∫⁻ x in Ioi C, ENNReal.ofReal (1 - Real.exp (- logUIp μ Z x)) ≤
          ∫⁻ ω, logUISupZ Z ω ∂μ ∧
        2⁻¹ * ∫⁻ x in Ioi C, ENNReal.ofReal (logUIp μ Z x) ≤
          ∫⁻ x in Ioi C, ENNReal.ofReal (1 - Real.exp (- logUIp μ Z x)) ∧
        2⁻¹ * ∫⁻ x in Ioi C, ENNReal.ofReal (logUIp μ Z x) =
          2⁻¹ * ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
            (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ ∧
        2⁻¹ * ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
            (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ ≤ ∫⁻ ω, logUISupZ Z ω ∂μ := by
  have hlim := (source_partiel2526_logui_p_limit (μ := μ) hm hint).2.2
  refine ⟨hlim, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 1 one_pos)
  have hC₀ : 0 < max a 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsmall : ∀ x, max a 1 ≤ x → logUIp μ Z x / 2 ≤ 1 - Real.exp (- logUIp μ Z x) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hC₀ hx
    exact source_partiel2526_logui_one_sub_exp (logUIp_spec hm hint hx0).2.2.1
      (ha x (le_trans (le_max_left _ _) hx)).le
  refine ⟨max a 1, hC₀, hsmall, fun C hC => ?_⟩
  have hC0 : 0 ≤ C := (lt_of_lt_of_le hC₀ hC).le
  have hA : ∫⁻ x in Ioi C, ENNReal.ofReal (1 - Real.exp (- logUIp μ Z x)) ≤
      ∫⁻ ω, logUISupZ Z ω ∂μ :=
    (lintegral_mono_set (Ioi_subset_Ioi hC0)).trans (source_partiel2526_logui_q2a hm hint hi heq).2
  have hB : 2⁻¹ * ∫⁻ x in Ioi C, ENNReal.ofReal (logUIp μ Z x) ≤
      ∫⁻ x in Ioi C, ENNReal.ofReal (1 - Real.exp (- logUIp μ Z x)) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
    have h := hsmall x (le_trans hC (mem_Ioi.1 hx).le)
    have hp0 := (logUIp_spec hm hint (lt_of_le_of_lt hC0 hx)).2.2.1
    calc 2⁻¹ * ENNReal.ofReal (logUIp μ Z x) = ENNReal.ofReal (logUIp μ Z x / 2) := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have hEq := logUI_lintegral_p hm hint hC0
  refine ⟨hA, hB, by rw [hEq], ?_⟩
  rw [← hEq]; exact hB.trans hA

/-! ### Question 2(c) (lines 291–295) and solution (lines 718–734) -/

/-- Pointwise core of 2(c): for `C ≥ 1` and `a ≥ 0`,
`a log⁺ a ≤ Σ_{n≥1} 1_{a≥nC}(a/n - C) + a (1 + log C)` (the sum is minorated through the
harmonic numbers, `H_N ≥ log(N+1)`). -/
theorem partiel2526_alog_le_sum {C a : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) :
    ENNReal.ofReal (a * log⁺ a) ≤
      (∑' n : ℕ, ENNReal.ofReal ({b : ℝ | ((n : ℝ) + 1) * C ≤ b}.indicator
        (fun b => b / ((n : ℝ) + 1) - C) a)) + ENNReal.ofReal (a * (1 + Real.log C)) := by
  have hC0 : 0 < C := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  by_cases haC : a < C
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    have h1 : log⁺ a ≤ log⁺ C := Real.posLog_le_posLog (by linarith) haC.le
    rw [Real.posLog_eq_log (x := C) (by rw [abs_of_pos hC0]; exact hC)] at h1
    calc a * log⁺ a ≤ a * Real.log C := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ a * (1 + Real.log C) := by nlinarith
  · push Not at haC
    have ha1 : 1 ≤ a := le_trans hC haC
    set N := ⌊a / C⌋₊ with hN
    have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hC0]; linarith)
    have hNle : (N : ℝ) * C ≤ a := by
      have := Nat.floor_le (div_nonneg ha hC0.le)
      rw [← hN] at this
      rwa [le_div_iff₀ hC0] at this
    have hNlt : a / C < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
    -- the finite sum
    have hterm : ∀ n ∈ Finset.range N, ((n : ℝ) + 1) * C ≤ a := by
      intro n hn
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.1 hn)
      nlinarith
    have hsum_le : ENNReal.ofReal (∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C)) ≤
        ∑' n : ℕ, ENNReal.ofReal ({b : ℝ | ((n : ℝ) + 1) * C ≤ b}.indicator
          (fun b => b / ((n : ℝ) + 1) - C) a) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
          (ENNReal.sum_le_tsum (Finset.range N))
        simp only [Set.indicator, mem_ofPred_eq, if_pos (hterm n hn)]
      · intro n hn
        have h := hterm n hn
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [sub_nonneg, le_div_iff₀ hp]; linarith
    have hharm : Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) := by
      have := log_add_one_le_harmonic N
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
      push_cast at this
      simpa [one_div] using this
    have hreal : a * Real.log a ≤ ∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C) +
        a * (1 + Real.log C) := by
      have hs : ∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C) =
          a * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) - N * C := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        simp [div_eq_mul_inv]
      have hlog : Real.log (a / C) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log (div_pos (by linarith) hC0) hNlt.le
      rw [Real.log_div (by linarith) hC0.ne'] at hlog
      rw [hs]
      nlinarith
    have hpl : log⁺ a = Real.log a := Real.posLog_eq_log (by rw [abs_of_nonneg ha]; exact ha1)
    rw [hpl]
    calc ENNReal.ofReal (a * Real.log a)
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C) +
            a * (1 + Real.log C)) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C)) +
            ENNReal.ofReal (a * (1 + Real.log C)) := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add_left hsum_le _

/-- Lines 291–295 and 718–734: `sup_{n≥1} |Z_n|/n ∈ L¹ ⇒ Z_1 log⁺|Z_1| ∈ L¹`; more
precisely, for every `C ≥ max(C₀,1)` (with `C₀` from 2(b)),
`E(|Z_1| log⁺|Z_1|) ≤ 2 E(sup_{n≥1}|Z_n|/n) + (1 + log C) E|Z_1|` (in `[0,∞]`). -/
theorem source_partiel2526_logui_q2c (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∃ C : ℝ, 1 ≤ C ∧ ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ ≤
      2 * ∫⁻ ω, logUISupZ Z ω ∂μ + ENNReal.ofReal ((1 + Real.log C) * ∫ ω, |Z 0 ω| ∂μ)) ∧
    (∫⁻ ω, logUISupZ Z ω ∂μ < ∞ → Integrable (fun ω => Z 0 ω * log⁺ |Z 0 ω|) μ) := by
  obtain ⟨-, C₀, hC₀, -, hC⟩ := source_partiel2526_logui_q2b hm hint hi heq
  set C := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hlogC : 0 ≤ 1 + Real.log C := by linarith [Real.log_nonneg hC1]
  obtain ⟨-, -, -, hT⟩ := hC C (le_max_left _ _)
  have hT2 : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
      (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ ≤ 2 * ∫⁻ ω, logUISupZ Z ω ∂μ := by
    calc _ = 2 * (2⁻¹ * ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
          (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right hT 2
  have hmeasT : Measurable fun ω => ∑' n : ℕ, ENNReal.ofReal
      ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) :=
    Measurable.ennreal_tsum fun n => ((((hm 0).abs.div_const _).sub_const C).indicator
        (measurableSet_le measurable_const (hm 0).abs)).ennreal_ofReal
  have hbound : ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ ≤
      2 * ∫⁻ ω, logUISupZ Z ω ∂μ + ENNReal.ofReal ((1 + Real.log C) * ∫ ω, |Z 0 ω| ∂μ) := by
    calc ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ
        ≤ ∫⁻ ω, ((∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
            (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω)) +
            ENNReal.ofReal (|Z 0 ω| * (1 + Real.log C))) ∂μ :=
          lintegral_mono fun ω => partiel2526_alog_le_sum hC1 (abs_nonneg (Z 0 ω))
      _ = ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
            (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * (1 + Real.log C)) ∂μ := lintegral_add_left hmeasT _
      _ ≤ _ := by
          refine add_le_add hT2 (le_of_eq ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal ((hint 0).abs.mul_const _)
            (ae_of_all _ fun ω => mul_nonneg (abs_nonneg _) hlogC), integral_mul_const, mul_comm]
  refine ⟨⟨C, hC1, hbound⟩, fun hfin => ?_⟩
  have hlt : ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hfin.ne,
      ENNReal.ofReal_ne_top⟩) hbound
  have hmeas : Measurable fun ω => |Z 0 ω| * log⁺ |Z 0 ω| :=
    (hm 0).abs.mul (partiel2526_measurable_posLog (hm 0).abs)
  have hI := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => mul_nonneg (abs_nonneg _) Real.posLog_nonneg)).1 hlt
  refine hI.mono' ((hm 0).mul (partiel2526_measurable_posLog (hm 0).abs)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.posLog_nonneg (x := |Z 0 ω|))]

/-! ### The detailed chain of the solution of 2(c) (lines 718–734) -/

/-- Sharp form of "minorer la somme par l'intégrale" (line 726): for `C > 0`, `a ≥ C`,
`N = ⌊a/C⌋`, `Σ_{n=1}^{N} (a/n - C) ≥ ∫_1^{a/C} (a/x - C) dx = a log(a/C) - a + C`. -/
theorem partiel2526_sum_ge_integral {C a : ℝ} (hC : 0 < C) (haC : C ≤ a) :
    (∫ x in (1 : ℝ)..a / C, (a / x - C)) = a * Real.log (a / C) - a + C ∧
    a * Real.log (a / C) - a + C ≤
      ∑ n ∈ Finset.range ⌊a / C⌋₊, (a / ((n : ℝ) + 1) - C) := by
  have ha : 0 < a := lt_of_lt_of_le hC haC
  set t := a / C with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hC]; linarith
  have hat : a = t * C := by rw [ht]; field_simp
  constructor
  · have hcont : ContinuousOn (fun x : ℝ => a / x) (Set.uIcc 1 t) := by
      refine continuousOn_const.div continuousOn_id fun x hx => ?_
      rw [Set.uIcc_of_le ht1] at hx; have := hx.1; positivity
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable) intervalIntegrable_const,
      intervalIntegral.integral_const]
    have : (∫ x in (1 : ℝ)..t, a / x) = a * Real.log t := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith), div_one]
    rw [this, smul_eq_mul, hat]; ring
  · set N := ⌊t⌋₊ with hN
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ht1)
    have hNt : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htN : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hs : ∑ n ∈ Finset.range N, (a / ((n : ℝ) + 1) - C) =
        a * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) - N * C := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [div_eq_mul_inv]
    have hharm : Real.log (N : ℝ) + 1 / (N : ℝ) ≤ ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) := by
      rw [hM, Finset.sum_range_succ]
      have := log_add_one_le_harmonic M
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
      push_cast at this ⊢
      have h2 : Real.log ((M : ℝ) + 1) ≤ ∑ x ∈ Finset.range M, 1 / ((x : ℝ) + 1) := by
        simpa [one_div] using this
      linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlog : Real.log t - Real.log N ≤ t / N - 1 := by
      rw [← Real.log_div (by linarith) hNpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hNpos)
    rw [hs]
    -- `a (log N + 1/N) - N C - (a log t - a + C) = -(C/N)(t-N)(t-N-1) + a(log N - log t + t/N - 1) ≥ 0`
    have key : a * (Real.log N + 1 / N) - N * C - (a * Real.log t - a + C) =
        -(C / N) * ((t - N) * (t - N - 1)) + a * (t / N - 1 - (Real.log t - Real.log N)) := by
      rw [hat]; field_simp; ring
    have h1 : 0 ≤ -(C / N) * ((t - N) * (t - N - 1)) := by
      have : (t - N) * (t - N - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have : 0 ≤ C / N := div_nonneg hC.le hNpos.le
      nlinarith
    have h2 : 0 ≤ a * (t / N - 1 - (Real.log t - Real.log N)) :=
      mul_nonneg ha.le (by linarith)
    have h3 : a * (Real.log N + 1 / N) ≤ a * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hharm ha.le
    linarith

/-- Lines 718–725: for every `C ≥ C₀` (with `C₀` as in 2(b)),
`2 E(sup_{n≥1}|Z_n|/n) ≥ E(Σ_{n≥1} 1_{|Z_1|/n ≥ C} ∫_C^{|Z_1|/n} dx)
 = E(1_{|Z_1|/C ≥ 1} Σ_{1≤n≤|Z_1|/C} (|Z_1|/n - C))` (expectations in `[0,∞]`, the equality
holding pointwise). -/
theorem source_partiel2526_logui_q2c_expand (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C, C₀ ≤ C →
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | C ≤ |Z 0 ω| / ((n : ℝ) + 1)}.indicator
          (fun ω => ∫ _x in C..|Z 0 ω| / ((n : ℝ) + 1), (1 : ℝ)) ω) ∂μ ≤
        2 * ∫⁻ ω, logUISupZ Z ω ∂μ ∧
      ∀ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | C ≤ |Z 0 ω| / ((n : ℝ) + 1)}.indicator
          (fun ω => ∫ _x in C..|Z 0 ω| / ((n : ℝ) + 1), (1 : ℝ)) ω) =
        ENNReal.ofReal ({ω | 1 ≤ |Z 0 ω| / C}.indicator (fun ω =>
          ∑ n ∈ Finset.range ⌊|Z 0 ω| / C⌋₊, (|Z 0 ω| / ((n : ℝ) + 1) - C)) ω) := by
  obtain ⟨-, C₀, hC₀, -, hC⟩ := source_partiel2526_logui_q2b hm hint hi heq
  refine ⟨C₀, hC₀, fun C hCC => ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le hC₀ hCC
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  -- the integrand equals the 2(b) integrand
  have hterm : ∀ ω (n : ℕ), {ω | C ≤ |Z 0 ω| / ((n : ℝ) + 1)}.indicator
      (fun ω => ∫ _x in C..|Z 0 ω| / ((n : ℝ) + 1), (1 : ℝ)) ω =
      {ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
        (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω := by
    intro ω n
    have hiff : C ≤ |Z 0 ω| / ((n : ℝ) + 1) ↔ ((n : ℝ) + 1) * C ≤ |Z 0 ω| := by
      rw [le_div_iff₀ (hpos n), mul_comm]
    by_cases h : ((n : ℝ) + 1) * C ≤ |Z 0 ω|
    · simp [Set.indicator, h, hiff.2 h, intervalIntegral.integral_const]
    · simp [Set.indicator, h, mt hiff.1 h]
  obtain ⟨-, -, -, hT⟩ := hC C hCC
  refine ⟨?_, fun ω => ?_⟩
  · simp_rw [hterm]
    calc _ = 2 * (2⁻¹ * ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
          (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right hT 2
  · simp_rw [hterm]
    set a := |Z 0 ω|
    have hfin : ∀ n ∉ Finset.range ⌊a / C⌋₊, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
        (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω) = 0 := by
      intro n hn
      have : ¬ ((n : ℝ) + 1) * C ≤ a := by
        intro h
        apply hn
        rw [Finset.mem_range]
        have : (n : ℝ) + 1 ≤ a / C := by rw [le_div_iff₀ hCpos]; exact h
        have := Nat.le_floor (show ((n + 1 : ℕ) : ℝ) ≤ a / C by exact_mod_cast this)
        omega
      simp [Set.indicator, a, this]
    rw [tsum_eq_sum hfin]
    have hnn : ∀ n ∈ Finset.range ⌊a / C⌋₊, 0 ≤ a / ((n : ℝ) + 1) - C := by
      intro n hn
      have h1 : (n : ℝ) + 1 ≤ ⌊a / C⌋₊ := by exact_mod_cast Finset.mem_range.1 hn
      have h2 : (⌊a / C⌋₊ : ℝ) ≤ a / C := Nat.floor_le (div_nonneg (abs_nonneg _) hCpos.le)
      rw [sub_nonneg, le_div_iff₀ (hpos n)]
      have := (le_div_iff₀ hCpos).1 (h1.trans h2)
      linarith
    have hmem : ∀ n ∈ Finset.range ⌊a / C⌋₊, ((n : ℝ) + 1) * C ≤ a := by
      intro n hn
      have h1 : (n : ℝ) + 1 ≤ ⌊a / C⌋₊ := by exact_mod_cast Finset.mem_range.1 hn
      have h2 : (⌊a / C⌋₊ : ℝ) ≤ a / C := Nat.floor_le (div_nonneg (abs_nonneg _) hCpos.le)
      exact (le_div_iff₀ hCpos).1 (h1.trans h2)
    rw [Finset.sum_congr rfl fun n hn => by
      simp only [Set.indicator, mem_ofPred_eq, a] at hmem ⊢; rw [if_pos (hmem n hn)]]
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    by_cases h1 : 1 ≤ a / C
    · simp [Set.indicator, a, h1]
    · have h0 : ⌊a / C⌋₊ = 0 := Nat.floor_eq_zero.2 (not_le.1 h1)
      simp [Set.indicator, a, h1, h0]

/-- Lines 726–734 (real form, under the hypothesis `sup_{n≥1}|Z_n|/n ∈ L¹` of 2(c), which makes
every term finite): for every `C ≥ max(C₀,1)`,
`2E(sup|Z_n|/n) ≥ E(1_{|Z_1|/C≥1} ∫_1^{|Z_1|/C}(|Z_1|/x - C)dx)
 ≥ C P(|Z_1| ≥ C) + E(|Z_1|(log(|Z_1|/C) - 1) 1_{|Z_1|/C≥1})
 ≥ -(1+log C) E|Z_1| + E(|Z_1| log⁺|Z_1|) - E(|Z_1| log|Z_1| 1_{1≤|Z_1|≤C})`,
all the variables involved being integrable. -/
theorem source_partiel2526_logui_q2c_chain (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (hfin : ∫⁻ ω, logUISupZ Z ω ∂μ < ∞) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C, max C₀ 1 ≤ C →
      Integrable (fun ω => {ω | 1 ≤ |Z 0 ω| / C}.indicator
        (fun ω => ∫ x in (1 : ℝ)..|Z 0 ω| / C, (|Z 0 ω| / x - C)) ω) μ ∧
      ∫ ω, {ω | 1 ≤ |Z 0 ω| / C}.indicator
          (fun ω => ∫ x in (1 : ℝ)..|Z 0 ω| / C, (|Z 0 ω| / x - C)) ω ∂μ ≤
        2 * (∫⁻ ω, logUISupZ Z ω ∂μ).toReal ∧
      C * μ.real {ω | C ≤ |Z 0 ω|} + ∫ ω, {ω | 1 ≤ |Z 0 ω| / C}.indicator
          (fun ω => |Z 0 ω| * (Real.log (|Z 0 ω| / C) - 1)) ω ∂μ ≤
        ∫ ω, {ω | 1 ≤ |Z 0 ω| / C}.indicator
          (fun ω => ∫ x in (1 : ℝ)..|Z 0 ω| / C, (|Z 0 ω| / x - C)) ω ∂μ ∧
      -(1 + Real.log C) * ∫ ω, |Z 0 ω| ∂μ + ∫ ω, |Z 0 ω| * log⁺ |Z 0 ω| ∂μ -
          ∫ ω, {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C}.indicator
            (fun ω => |Z 0 ω| * Real.log |Z 0 ω|) ω ∂μ ≤
        C * μ.real {ω | C ≤ |Z 0 ω|} + ∫ ω, {ω | 1 ≤ |Z 0 ω| / C}.indicator
          (fun ω => |Z 0 ω| * (Real.log (|Z 0 ω| / C) - 1)) ω ∂μ := by
  obtain ⟨-, C₀, hC₀, -, hCb⟩ := source_partiel2526_logui_q2b hm hint hi heq
  refine ⟨C₀, hC₀, fun C hCC => ?_⟩
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) hCC
  have hCpos : 0 < C := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  obtain ⟨-, -, -, hT⟩ := hCb C (le_trans (le_max_left _ _) hCC)
  have hA := (hm 0).abs
  set S : Set Ω := {ω | 1 ≤ |Z 0 ω| / C} with hSdef
  have hSmeas : MeasurableSet S := measurableSet_le measurable_const (hA.div_const C)
  have hSeq : S = {ω | C ≤ |Z 0 ω|} := by
    ext ω; simp only [hSdef, mem_ofPred_eq]; rw [le_div_iff₀ hCpos, one_mul]
  -- closed form of the integrand
  let g : Ω → ℝ := fun ω => |Z 0 ω| * Real.log (|Z 0 ω| / C) - |Z 0 ω| + C
  have hf1 : (fun ω => S.indicator
      (fun ω => ∫ x in (1 : ℝ)..|Z 0 ω| / C, (|Z 0 ω| / x - C)) ω) = S.indicator g := by
    funext ω
    by_cases h : ω ∈ S
    · have hC' : C ≤ |Z 0 ω| := by rw [hSeq] at h; exact h
      simp only [Set.indicator_of_mem h, g]
      exact (partiel2526_sum_ge_integral hCpos hC').1
    · simp only [Set.indicator_of_notMem h]
  have hgm : Measurable g :=
    ((hA.mul (Real.measurable_log.comp (hA.div_const C))).sub hA).add_const C
  have hg_nn : ∀ ω, 0 ≤ S.indicator g ω := by
    intro ω
    by_cases h : ω ∈ S
    · have hC' : C ≤ |Z 0 ω| := by rw [hSeq] at h; exact h
      rw [Set.indicator_of_mem h]
      show (0 : ℝ) ≤ |Z 0 ω| * Real.log (|Z 0 ω| / C) - |Z 0 ω| + C
      rw [← (partiel2526_sum_ge_integral hCpos hC').1]
      refine intervalIntegral.integral_nonneg (by rw [hSdef] at h; exact h) fun x hx => ?_
      have hx0 : 0 < x := by linarith [hx.1]
      rw [sub_nonneg, le_div_iff₀ hx0]
      have := hx.2
      rw [le_div_iff₀ hCpos] at this; linarith
    · rw [Set.indicator_of_notMem h]
  -- comparison with the 2(b) sum
  set T : Ω → ℝ≥0∞ := fun ω => ∑' n : ℕ, ENNReal.ofReal ({ω | ((n : ℝ) + 1) * C ≤ |Z 0 ω|}.indicator
    (fun ω => |Z 0 ω| / ((n : ℝ) + 1) - C) ω)
  have hgT : ∀ ω, ENNReal.ofReal (S.indicator g ω) ≤ T ω := by
    intro ω
    by_cases h : ω ∈ S
    · have hC' : C ≤ |Z 0 ω| := by rw [hSeq] at h; exact h
      rw [Set.indicator_of_mem h]
      have h2 := (partiel2526_sum_ge_integral hCpos hC').2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
      have hmem : ∀ n ∈ Finset.range ⌊|Z 0 ω| / C⌋₊, ((n : ℝ) + 1) * C ≤ |Z 0 ω| := by
        intro n hn
        have h1 : (n : ℝ) + 1 ≤ ⌊|Z 0 ω| / C⌋₊ := by exact_mod_cast Finset.mem_range.1 hn
        have h2 : (⌊|Z 0 ω| / C⌋₊ : ℝ) ≤ |Z 0 ω| / C :=
          Nat.floor_le (div_nonneg (abs_nonneg _) hCpos.le)
        exact (le_div_iff₀ hCpos).1 (h1.trans h2)
      rw [ENNReal.ofReal_sum_of_nonneg fun n hn => by
        rw [sub_nonneg, le_div_iff₀ (hpos n)]; linarith [hmem n hn]]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) (ENNReal.sum_le_tsum _)
      simp only [Set.indicator, mem_ofPred_eq, if_pos (hmem n hn)]
    · rw [Set.indicator_of_notMem h, ENNReal.ofReal_zero]; exact zero_le
  have hTle : ∫⁻ ω, T ω ∂μ ≤ 2 * ∫⁻ ω, logUISupZ Z ω ∂μ := by
    calc _ = 2 * (2⁻¹ * ∫⁻ ω, T ω ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right hT 2
  have h2fin : 2 * ∫⁻ ω, logUISupZ Z ω ∂μ ≠ ∞ := ENNReal.mul_ne_top (by simp) hfin.ne
  have hglt : ∫⁻ ω, ENNReal.ofReal (S.indicator g ω) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top h2fin ((lintegral_mono hgT).trans hTle)
  have hgint : Integrable (S.indicator g) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hgm.indicator hSmeas).aestronglyMeasurable
      (ae_of_all _ hg_nn)).1 hglt
  -- integrability of `|Z| log⁺ |Z|` (question 2(c))
  have hL : Integrable (fun ω => |Z 0 ω| * log⁺ |Z 0 ω|) μ :=
    ((source_partiel2526_logui_q2c hm hint hi heq).2 hfin).abs.congr
      (ae_of_all _ fun ω => by
        simp only; rw [abs_mul, abs_of_nonneg (Real.posLog_nonneg (x := |Z 0 ω|))])
  -- the pieces
  let h1f : Ω → ℝ := fun ω => S.indicator (fun ω => |Z 0 ω| * (Real.log (|Z 0 ω| / C) - 1)) ω
  have hsplit : S.indicator g = fun ω => C * S.indicator (fun _ => (1 : ℝ)) ω + h1f ω := by
    funext ω
    by_cases h : ω ∈ S
    · simp only [Set.indicator_of_mem h, g, h1f]; ring
    · simp only [Set.indicator_of_notMem h, h1f]; ring
  have hind1 : Integrable (fun ω => C * S.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hSmeas).const_mul C
  have hh1 : Integrable h1f μ := by
    have : h1f = fun ω => S.indicator g ω - C * S.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω; rw [hsplit]; ring
    rw [this]; exact hgint.sub hind1
  have hPS : ∫ ω, C * S.indicator (fun _ => (1 : ℝ)) ω ∂μ = C * μ.real {ω | C ≤ |Z 0 ω|} := by
    rw [integral_const_mul, integral_indicator_const _ hSmeas, smul_eq_mul, mul_one, hSeq]
  let kf : Ω → ℝ := fun ω => {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C}.indicator
    (fun ω => |Z 0 ω| * Real.log |Z 0 ω|) ω
  have hkset : MeasurableSet {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C} :=
    (measurableSet_le measurable_const hA).inter (measurableSet_le hA measurable_const)
  have hk : Integrable kf μ := by
    refine hL.mono' ((hA.mul (Real.measurable_log.comp hA)).indicator hkset).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [kf, Set.indicator]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg h.1)),
        Real.posLog_eq_log (by rw [abs_abs]; exact h.1)]
    · simp only [norm_zero]; exact mul_nonneg (abs_nonneg _) Real.posLog_nonneg
  refine ⟨hf1 ▸ hgint, ?_, ?_, ?_⟩
  · rw [hf1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn)
      (hgm.indicator hSmeas).aestronglyMeasurable]
    calc (∫⁻ ω, ENNReal.ofReal (S.indicator g ω) ∂μ).toReal
        ≤ (2 * ∫⁻ ω, logUISupZ Z ω ∂μ).toReal :=
          ENNReal.toReal_mono h2fin ((lintegral_mono hgT).trans hTle)
      _ = 2 * (∫⁻ ω, logUISupZ Z ω ∂μ).toReal := by rw [ENNReal.toReal_mul]; simp
  · rw [hf1, hsplit, integral_add hind1 hh1, hPS]
  · rw [← hPS, ← integral_add hind1 hh1]
    have H1 : Integrable (fun ω => -(1 + Real.log C) * |Z 0 ω|) μ := (hint 0).abs.const_mul _
    have H2 : Integrable (fun ω => -(1 + Real.log C) * |Z 0 ω| + |Z 0 ω| * log⁺ |Z 0 ω|) μ :=
      H1.add hL
    have heqL : -(1 + Real.log C) * ∫ ω, |Z 0 ω| ∂μ + ∫ ω, |Z 0 ω| * log⁺ |Z 0 ω| ∂μ -
        ∫ ω, kf ω ∂μ =
        ∫ ω, (-(1 + Real.log C) * |Z 0 ω| + |Z 0 ω| * log⁺ |Z 0 ω| - kf ω) ∂μ := by
      rw [integral_sub H2 hk, integral_add H1 hL, integral_const_mul]
    refine le_trans (le_of_eq heqL) ?_
    refine integral_mono (H2.sub hk) (hind1.add hh1) fun ω => ?_
    simp only [kf, h1f]
    set a := |Z 0 ω| with ha
    have ha0 : 0 ≤ a := abs_nonneg _
    by_cases hS : ω ∈ S
    · have hC' : C ≤ a := by rw [hSeq] at hS; exact hS
      have ha1 : 1 ≤ a := le_trans hC1 hC'
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, Real.posLog_eq_log
        (by rw [abs_of_nonneg ha0]; exact ha1), Real.log_div (by linarith) hCpos.ne']
      have hk0 : 0 ≤ {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C}.indicator
          (fun ω => |Z 0 ω| * Real.log |Z 0 ω|) ω := by
        simp only [Set.indicator]; split_ifs with h
        · exact mul_nonneg (abs_nonneg _) (Real.log_nonneg h.1)
        · exact le_rfl
      nlinarith
    · have hlt : a < C := by rw [hSeq] at hS; exact not_le.1 hS
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS]
      by_cases h1 : 1 ≤ a
      · have hmem : ω ∈ {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C} := ⟨h1, hlt.le⟩
        rw [Set.indicator_of_mem hmem, Real.posLog_eq_log (by rw [abs_of_nonneg ha0]; exact h1)]
        nlinarith
      · have hmem : ω ∉ {ω | 1 ≤ |Z 0 ω| ∧ |Z 0 ω| ≤ C} := fun h => h1 h.1
        rw [Set.indicator_of_notMem hmem,
          (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg ha0]; exact (not_le.1 h1).le)]
        nlinarith

/-! ### The main equivalence (lines 248–254) -/

/-- Lines 248–254 (the goal of the exercise): for i.i.d. integrable real `Z_n`,
`Z_1 log⁺|Z_1| ∈ L¹ ⇔ sup_{n≥1} |Z_n|/n ∈ L¹`. -/
theorem source_partiel2526_logui_equivalence (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    Integrable (fun ω => Z 0 ω * log⁺ |Z 0 ω|) μ ↔ ∫⁻ ω, logUISupZ Z ω ∂μ < ∞ := by
  obtain ⟨h1, h2⟩ := source_partiel2526_logui_q1c hm hint hi heq
  exact ⟨fun h => h2 (h1 h), (source_partiel2526_logui_q2c hm hint hi heq).2⟩

end Model

end
end ProSto.Martingales
