import ProSto.Exams.SourceV2Partiel2627Ex4LLogL

/-!
# Partiel 2026–2027, exercise « Condition `L log L` et martingales sous-multiplicatives »
(question 6: boundedness in `L^p`, `p > 1`)

Source: `partiel-prosto-2026-2027.tex`, statement lines 248–274, solution lines 692–725.
Same standing model as `ProSto.Exams.SourceV2Partiel2627Ex4LLogL`, plus:

* the hypothesis of Q4 (line 239–240): `c ≥ 1` and almost surely `X_n ≤ c X_{n-1}` for `n ≥ 1`
  (`hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω`);
* the hypothesis of Q6 (lines 248–254), `P2627H6 μ 𝓕 X`: for every `f : ℝ₊ → ℝ` convex
  (modelled as `f : ℝ → ℝ` with `ConvexOn ℝ (Ici 0) f`, only its values on `[0,∞)` are used),
  and all `k, l`, `E[f(X_{k+l}/X_k) | 𝓕_k] ≤ E[f(X_l)]` a.s. on `{X_k > 0}`.  The quotient is
  Lean's real division, which is `0` on `{X_k = 0}`, exactly the source convention.  Under the
  growth hypothesis all variables `f(X_{k+l}/X_k)` and `f(X_l)` are bounded and measurable
  (`p2627_convex_integrable`), so the conditional expectation and the expectation are the genuine
  ones (no junk value of `condExp`/`integral` intervenes).

The hypotheses of Q4 and Q6 are "on suppose" statements: they are hypotheses of the
dependent theorems.  `p2627_hypotheses_satisfiable` shows they are jointly satisfiable.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProSto.Exams.P2627Ex4
noncomputable section

open ProSto.Martingales

/-- Hypothesis of Q6, lines 248–254 (quotient `= 0` on `{X_k = 0}`, Lean's `x / 0 = 0`). -/
def P2627H6 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝓕 : Filtration ℕ m0)
    (X : ℕ → Ω → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ (Ici 0) f → ∀ k l : ℕ,
    ∀ᵐ ω ∂μ, 0 < X k ω → μ[fun ω => f (X (k + l) ω / X k ω) | 𝓕 k] ω ≤ ∫ ω', f (X l ω') ∂μ

/-! ### Convex functions on `[0,∞)` -/

/-- A finite convex function on `ℝ₊` is bounded on each compact interval `[0,B]`
(solution, lines 694–696). -/
theorem p2627_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M, ∀ x ∈ Icc 0 B, |f x| ≤ M := by
  have hup : ∀ y ∈ Icc 0 B, f y ≤ max (f 0) (f B) := fun y hy =>
    hf.le_on_segment (Set.mem_Ici.2 (le_refl (0 : ℝ))) (show B ∈ Ici 0 from hB)
      (by rw [segment_eq_Icc hB]; exact hy)
  refine ⟨|max (f 0) (f B)| + |2 * f (B / 2) - max (f 0) (f B)|, fun x hx => ?_⟩
  have hlow : 2 * f (B / 2) - max (f 0) (f B) ≤ f x := by
    have hx' : x ∈ Ici (0 : ℝ) := hx.1
    have hy : B - x ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith [hx.2]
    have h := hf.2 hx' hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    have h2 : 1 / 2 * x + 1 / 2 * (B - x) = B / 2 := by ring
    rw [h2] at h
    have := hup (B - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith
  rw [abs_le]; constructor
  · have := neg_abs_le (2 * f (B / 2) - max (f 0) (f B))
    have := abs_nonneg (max (f 0) (f B))
    linarith
  · have := le_abs_self (max (f 0) (f B))
    have := abs_nonneg (2 * f (B / 2) - max (f 0) (f B))
    linarith [hup x hx]

theorem p2627_convex_continuousOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) :
    ContinuousOn f (Ioi 0) := by
  have := hf.continuousOn_interior
  rwa [interior_Ici] at this

/-- `f ∘ Y` is measurable for `f` convex on `ℝ₊` and `Y ≥ 0` measurable. -/
theorem p2627_convex_measurable_comp {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) :
    Measurable fun ω => f (Y ω) := by
  classical
  have hF : Measurable ((Ioi (0 : ℝ)).piecewise f (fun _ => f 0)) :=
    (p2627_convex_continuousOn hf).measurable_piecewise continuousOn_const measurableSet_Ioi
  have : (fun ω => f (Y ω)) = (Ioi (0 : ℝ)).piecewise f (fun _ => f 0) ∘ Y := by
    funext ω
    simp only [Function.comp, Set.piecewise, mem_Ioi]
    split_ifs with h
    · rfl
    · rw [le_antisymm (not_lt.1 h) (hY0 ω)]
  rw [this]; exact hF.comp hY

theorem p2627_convex_integrable {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {B : ℝ} (hYB : ∀ᵐ ω ∂μ, Y ω ≤ B) :
    Integrable (fun ω => f (Y ω)) μ := by
  obtain ⟨M, hM⟩ := p2627_convex_bdd hf (B := max B 0) (le_max_right _ _)
  refine Integrable.of_bound (p2627_convex_measurable_comp hf hY hY0).aestronglyMeasurable M ?_
  filter_upwards [hYB] with ω h
  rw [Real.norm_eq_abs]
  exact hM _ ⟨hY0 ω, h.trans (le_max_left _ _)⟩

section Model

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem p2627_ae_growth {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) :
    ∀ᵐ ω ∂μ, ∀ k j, X (k + j) ω ≤ c ^ j * X k ω := by
  filter_upwards [hc] with ω h k j
  induction j with
  | zero => simp
  | succ j ih =>
    have := h (k + j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [← add_assoc]
    calc X (k + j + 1) ω ≤ c * X (k + j) ω := this
      _ ≤ c * (c ^ j * X k ω) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = c ^ (j + 1) * X k ω := by ring

omit [IsProbabilityMeasure μ] in
/-- `0 ≤ X_n ≤ c^n` almost surely (solution, lines 694–695 and 721). -/
theorem p2627_ae_bound (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) :
    ∀ᵐ ω ∂μ, ∀ n, X n ω ≤ c ^ n := by
  filter_upwards [p2627_ae_growth hc1 hc, hX0] with ω h h0 n
  have := h 0 n
  simp only [zero_add] at this
  simp only [Pi.one_apply] at h0
  rwa [h0, mul_one] at this

omit [IsProbabilityMeasure μ] in
/-- Almost surely, for `k ≤ n`, `X_n / X_k ∈ [0, c^{n-k}]` (solution, lines 704–705). -/
theorem p2627_ae_quot (hpos : ∀ n ω, 0 ≤ X n ω) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) :
    ∀ᵐ ω ∂μ, ∀ k n, k ≤ n → X n ω / X k ω ∈ Icc 0 (c ^ (n - k)) := by
  filter_upwards [p2627_ae_growth hc1 hc] with ω h k n hkn
  refine ⟨div_nonneg (hpos n ω) (hpos k ω), ?_⟩
  rcases (hpos k ω).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ h0]
    have := h k (n - k)
    rwa [Nat.add_sub_cancel' hkn] at this

theorem p2627_sv_eq {T : Ω → WithTop ℕ} {ω : Ω} {k : ℕ} (h : T ω = k) :
    stoppedValue X T ω = X k ω := by
  simp only [stoppedValue, h]; rfl

/-! ### Solution of Q6(i), lines 692–696: Jensen, `(f(X_j))_j` is a submartingale -/

omit [IsProbabilityMeasure μ] in
theorem p2627_meas_F' (hmart : Martingale X 𝓕 μ) (k : ℕ) : Measurable[𝓕 k] (X k) :=
  (hmart.1 k).measurable

/-- Core of the conditional Jensen step: for `m ≤ n` and `G ∈ 𝓕_m`,
`E[f(X_m) 1_G] ≤ E[f(X_n) 1_G]`.  (A convex `f` on `ℝ₊` may jump up at `0`; the argument uses
Mathlib's conditional Jensen for the continuous translates `f(· + δ)`, the fact that `X_n = 0`
a.s. on `{X_m = 0}`, and `δ ↓ 0`.) -/
theorem p2627_jensen_set (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) {m n : ℕ} (hmn : m ≤ n) {G : Set Ω}
    (hG : MeasurableSet[𝓕 m] G) :
    ∫ ω in G, f (X m ω) ∂μ ≤ ∫ ω in G, f (X n ω) ∂μ := by
  have hm := p2627_meas hmart
  have hbd := p2627_ae_bound hX0 hc1 hc
  have hG0 : MeasurableSet G := 𝓕.le m _ hG
  -- integrability of `f(X_j + a)` for `0 ≤ a ≤ 1`
  have hint : ∀ j (a : ℝ), 0 ≤ a → a ≤ 1 → Integrable (fun ω => f (X j ω + a)) μ := by
    intro j a ha0 ha1
    refine p2627_convex_integrable hf ((hm j).add_const a) (fun ω => by linarith [hpos j ω])
      (B := c ^ j + 1) ?_
    filter_upwards [hbd] with ω h; linarith [h j]
  have hint0 : ∀ j, Integrable (fun ω => f (X j ω)) μ := fun j => by
    simpa using hint j 0 le_rfl zero_le_one
  -- Step 1: Jensen for the translates
  have hJ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ω in G, f (X m ω + δ) ∂μ ≤ ∫ ω in G, f (X n ω + δ) ∂μ := by
    intro δ hδ hδ1
    have hcvx : ConvexOn ℝ (Ici 0) (fun x => f (x + δ)) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : x + δ ∈ Ici (0 : ℝ) := by simp only [mem_Ici] at hx ⊢; linarith
      have hy' : y + δ ∈ Ici (0 : ℝ) := by simp only [mem_Ici] at hy ⊢; linarith
      have := hf.2 hx' hy' ha hb hab
      simp only [smul_eq_mul] at this ⊢
      have he : a * (x + δ) + b * (y + δ) = a * x + b * y + δ := by
        rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul]
      rwa [he] at this
    have hcont : ContinuousOn (fun x => f (x + δ)) (Ici 0) :=
      (p2627_convex_continuousOn hf).comp (continuousOn_id.add continuousOn_const)
        fun x hx => by simp only [mem_Ici, mem_Ioi] at hx ⊢; linarith
    have hJen := hcvx.map_condExp_le (𝓕.le m) hcont.lowerSemicontinuousOn
      (ae_of_all _ fun ω => (hpos n ω : 0 ≤ X n ω)) isClosed_Ici (hmart.integrable n)
      (hint n δ hδ.le hδ1)
    have hle : (fun ω => f (X m ω + δ)) ≤ᵐ[μ] μ[fun ω => f (X n ω + δ) | 𝓕 m] := by
      filter_upwards [hJen, hmart.condExp_ae_eq hmn] with ω h1 h2
      simp only [Function.comp] at h1
      rwa [h2] at h1
    rw [← setIntegral_condExp (𝓕.le m) (hint n δ hδ.le hδ1) hG]
    exact setIntegral_mono_ae (hint m δ hδ.le hδ1).integrableOn integrable_condExp.integrableOn hle
  -- Step 2: `X_n = 0` a.s. on `{X_m = 0}`
  set A : Set Ω := {ω | 0 < X m ω} with hAdef
  have hA : MeasurableSet[𝓕 m] A := measurableSet_lt measurable_const (p2627_meas_F' hmart m)
  have hA0 : MeasurableSet A := 𝓕.le m _ hA
  have hzero : ∀ᵐ ω ∂μ, ω ∉ A → X n ω = 0 := by
    have h1 : ∫ ω in Aᶜ, X n ω ∂μ = 0 := by
      rw [← hmart.setIntegral_eq hmn hA.compl]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
      simp only [hAdef, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
      exact le_antisymm hω (hpos m ω)
    have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => hpos n ω)
      (hmart.integrable n).integrableOn).1 h1
    rw [EventuallyEq, ae_restrict_iff' hA0.compl] at h2
    filter_upwards [h2] with ω h hω
    exact h hω
  have hXm0 : ∀ ω, ω ∉ A → X m ω = 0 := fun ω hω => by
    simp only [hAdef, mem_ofPred_eq, not_lt] at hω
    exact le_antisymm hω (hpos m ω)
  -- on `G \ A`, any `h(X_n)` and `h(X_m)` have the same integral
  have hdiff : ∀ h : ℝ → ℝ, ∫ ω in G \ A, h (X n ω) ∂μ = ∫ ω in G \ A, h (X m ω) ∂μ := by
    intro h
    refine setIntegral_congr_ae (hG0.diff hA0) ?_
    filter_upwards [hzero] with ω hz hω
    rw [hz hω.2, hXm0 ω hω.2]
  have hsplit : ∀ j (a : ℝ), 0 ≤ a → a ≤ 1 → ∫ ω in G, f (X j ω + a) ∂μ =
      ∫ ω in G ∩ A, f (X j ω + a) ∂μ + ∫ ω in G \ A, f (X j ω + a) ∂μ := fun j a ha ha1 =>
    (integral_inter_add_sdiff hA0 (hint j a ha ha1).integrableOn).symm
  -- Step 3: inequality on `G ∩ A` for the translates
  have hJA : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ω in G ∩ A, f (X m ω + δ) ∂μ ≤ ∫ ω in G ∩ A, f (X n ω + δ) ∂μ := by
    intro δ hδ hδ1
    have := hJ δ hδ hδ1
    rw [hsplit m δ hδ.le hδ1, hsplit n δ hδ.le hδ1, hdiff (fun x => f (x + δ))] at this
    linarith
  -- convexity: `f(x+δ) ≤ (1-δ) f(x) + δ f(x+1)`
  have hconv : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      f (x + δ) ≤ (1 - δ) * f x + δ * f (x + 1) := by
    intro δ hδ hδ1 x hx
    have := hf.2 (show x ∈ Ici (0 : ℝ) from hx) (show x + 1 ∈ Ici (0 : ℝ) by
      simp only [mem_Ici]; linarith) (by linarith : 0 ≤ 1 - δ) hδ (by ring)
    simp only [smul_eq_mul] at this
    have he : (1 - δ) * x + δ * (x + 1) = x + δ := by ring
    rwa [he] at this
  have hRHS : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ ω in G ∩ A, f (X m ω + δ) ∂μ ≤
      (1 - δ) * ∫ ω in G ∩ A, f (X n ω) ∂μ + δ * ∫ ω in G ∩ A, f (X n ω + 1) ∂μ := by
    intro δ hδ hδ1
    refine (hJA δ hδ hδ1).trans ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hint0 n).integrableOn.const_mul _) ((hint n 1 zero_le_one le_rfl).integrableOn.const_mul _)]
    exact setIntegral_mono (hint n δ hδ.le hδ1).integrableOn
      (((hint0 n).integrableOn.const_mul _).add
        ((hint n 1 zero_le_one le_rfl).integrableOn.const_mul _))
      fun ω => hconv δ hδ.le hδ1 (X n ω) (hpos n ω)
  -- Step 4: `δ_k = 1/(k+1) ↓ 0`, dominated convergence on `G ∩ A`
  obtain ⟨M, hM⟩ := p2627_convex_bdd hf (B := c ^ m + 1) (by positivity)
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlimL : Tendsto (fun k : ℕ => ∫ ω in G ∩ A, f (X m ω + 1 / ((k : ℝ) + 1)) ∂μ) atTop
      (𝓝 (∫ ω in G ∩ A, f (X m ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (hint m _ (hδpos k).le (hδ1 k)).aestronglyMeasurable.restrict)
      (integrable_const M) (fun k => ?_) ?_
    · refine ae_restrict_of_ae ?_
      filter_upwards [hbd] with ω h
      rw [Real.norm_eq_abs]
      exact hM _ ⟨by linarith [hpos m ω, hδpos k], by linarith [h m, hδ1 k]⟩
    · rw [ae_restrict_iff' (hG0.inter hA0)]
      refine ae_of_all _ fun ω hω => ?_
      have hX : 0 < X m ω := hω.2
      have hcont : ContinuousAt f (X m ω) :=
        (p2627_convex_continuousOn hf).continuousAt (Ioi_mem_nhds hX)
      have h2 : Tendsto (fun k : ℕ => X m ω + 1 / ((k : ℝ) + 1)) atTop (𝓝 (X m ω)) := by
        have := (tendsto_const_nhds (x := X m ω)).add hδ
        rwa [add_zero] at this
      exact hcont.tendsto.comp h2
  have hlimR : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) * ∫ ω in G ∩ A, f (X n ω) ∂μ +
      1 / ((k : ℝ) + 1) * ∫ ω in G ∩ A, f (X n ω + 1) ∂μ) atTop
      (𝓝 (∫ ω in G ∩ A, f (X n ω) ∂μ)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).mul (tendsto_const_nhds (x := ∫ ω in G ∩ A, f (X n ω) ∂μ))).add
      (hδ.mul (tendsto_const_nhds (x := ∫ ω in G ∩ A, f (X n ω + 1) ∂μ)))
    simpa using this
  have hGA : ∫ ω in G ∩ A, f (X m ω) ∂μ ≤ ∫ ω in G ∩ A, f (X n ω) ∂μ :=
    le_of_tendsto_of_tendsto' hlimL hlimR fun k => hRHS _ (hδpos k) (hδ1 k)
  have h0m := hsplit m 0 le_rfl zero_le_one
  have h0n := hsplit n 0 le_rfl zero_le_one
  simp only [add_zero] at h0m h0n
  rw [h0m, h0n, hdiff f]
  linarith

/-- Solution of Q6(i), lines 692–694: by conditional Jensen, `(f(X_j))_j` is a submartingale
for every convex `f` on `ℝ₊`; hence `E[f(X_{n-k})] ≤ E[f(X_n)]` for `0 ≤ k ≤ n`. -/
theorem source_p2627_q6_jensen (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) :
    Submartingale (fun j ω => f (X j ω)) 𝓕 μ ∧
    ∀ n k, k ≤ n → ∫ ω, f (X (n - k) ω) ∂μ ≤ ∫ ω, f (X n ω) ∂μ := by
  have hbd := p2627_ae_bound hX0 hc1 hc
  have hint : ∀ j, Integrable (fun ω => f (X j ω)) μ := fun j =>
    p2627_convex_integrable hf (p2627_meas hmart j) (hpos j) (B := c ^ j)
      (by filter_upwards [hbd] with ω h; exact h j)
  have hsub : Submartingale (fun j ω => f (X j ω)) 𝓕 μ := by
    refine submartingale_of_setIntegral_le (fun j => ?_) hint fun i j hij s hs =>
      p2627_jensen_set hmart hpos hX0 hc1 hc hf hij hs
    exact (p2627_convex_measurable_comp hf (p2627_meas_F' hmart j) (hpos j)).stronglyMeasurable
  refine ⟨hsub, fun n k hk => ?_⟩
  have := p2627_jensen_set hmart hpos hX0 hc1 hc hf (Nat.sub_le n k) (G := univ)
    MeasurableSet.univ
  simpa only [Measure.restrict_univ] using this

/-- Solution of Q6(i), lines 694–696: the expectations are finite, since `0 ≤ X_j ≤ c^j`
a.s. and a finite convex function on `ℝ₊` is bounded on each compact interval. -/
theorem source_p2627_q6_finite (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) (j : ℕ) :
    (∀ᵐ ω ∂μ, X j ω ∈ Icc 0 (c ^ j)) ∧ (∃ M, ∀ x ∈ Icc 0 (c ^ j), |f x| ≤ M) ∧
    Integrable (fun ω => f (X j ω)) μ := by
  have hbd := p2627_ae_bound hX0 hc1 hc
  refine ⟨by filter_upwards [hbd] with ω h; exact ⟨hpos j ω, h j⟩,
    p2627_convex_bdd hf (by positivity), ?_⟩
  exact p2627_convex_integrable hf (p2627_meas hmart j) (hpos j) (B := c ^ j)
    (by filter_upwards [hbd] with ω h; exact h j)

/-! ### Question 6(i) (lines 258–264) and its solution (lines 696–705) -/

/-- Solution of Q6(i), lines 704–705: on `{T = k}`, `k ≤ n`, the quotient `X_n / X_T` lies in
`[0, c^{n-k}]`; so the left-hand expectations are well defined (integrable). -/
theorem source_p2627_q6i_welldefined (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T) (n : ℕ) :
    (∀ᵐ ω ∂μ, ∀ k ≤ n, T ω = k → X n ω / stoppedValue X T ω ∈ Icc 0 (c ^ (n - k))) ∧
    Integrable ({ω | T ω ≤ n}.indicator fun ω => f (X n ω / stoppedValue X T ω)) μ := by
  have hm := p2627_meas hmart
  have hq := p2627_ae_quot hpos hc1 hc
  refine ⟨by
    filter_upwards [hq] with ω h k hk hTk
    rw [p2627_sv_eq hTk]; exact h k n hk, ?_⟩
  have : ({ω | T ω ≤ n}.indicator fun ω => f (X n ω / stoppedValue X T ω)) =
      fun ω => ∑ k ∈ Finset.range (n+1),
        {ω | T ω = k}.indicator (fun ω => f (X n ω / X k ω)) ω :=
    funext fun ω => p2627_indicator_le_eq_sum T (fun k ω => f (X n ω / X k ω)) n ω
  rw [this]
  refine integrable_finsetSum _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine Integrable.indicator ?_ (𝓕.le k _ (p2627_measurableSet_eq hT k))
  exact p2627_convex_integrable hf ((hm n).div (hm k))
    (fun ω => div_nonneg (hpos n ω) (hpos k ω)) (B := c ^ (n - k))
    (by filter_upwards [hq] with ω h; exact (h k n hkn).2)

/-- Solution of Q6(i), lines 696–702, each step: decomposing along `{T = k} ∈ 𝓕_k` and using
the hypothesis with `l = n - k`,
`E[f(X_n/X_T) 1_{T≤n}] ≤ ∑_{k≤n} P(T=k) E[f(X_{n-k})] ≤ P(T ≤ n) E[f(X_n)]`. -/
theorem source_p2627_q6i_chain (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (hH6 : P2627H6 μ 𝓕 X) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T)
    (hTpos : ∀ᵐ ω ∂μ, T ω ≠ ⊤ → 0 < stoppedValue X T ω) (n : ℕ) :
    ∫ ω, {ω | T ω ≤ n}.indicator (fun ω => f (X n ω / stoppedValue X T ω)) ω ∂μ ≤
      ∑ k ∈ Finset.range (n+1), μ.real {ω | T ω = k} * ∫ ω, f (X (n - k) ω) ∂μ ∧
    ∑ k ∈ Finset.range (n+1), μ.real {ω | T ω = k} * ∫ ω, f (X (n - k) ω) ∂μ ≤
      μ.real {ω | T ω ≤ n} * ∫ ω, f (X n ω) ∂μ := by
  have hm := p2627_meas hmart
  have hq := p2627_ae_quot hpos hc1 hc
  have hgint : ∀ k ≤ n, Integrable (fun ω => f (X n ω / X k ω)) μ := fun k hk =>
    p2627_convex_integrable hf ((hm n).div (hm k))
      (fun ω => div_nonneg (hpos n ω) (hpos k ω)) (B := c ^ (n - k))
      (by filter_upwards [hq] with ω h; exact (h k n hk).2)
  have hstep : ∀ k ≤ n, ∫ ω, {ω | T ω = k}.indicator (fun ω => f (X n ω / X k ω)) ω ∂μ ≤
      μ.real {ω | T ω = k} * ∫ ω, f (X (n - k) ω) ∂μ := by
    intro k hk
    have hS : MeasurableSet[𝓕 k] {ω | T ω = k} := p2627_measurableSet_eq hT k
    rw [integral_indicator (𝓕.le k _ hS), ← setIntegral_condExp (𝓕.le k) (hgint k hk) hS]
    have hH := hH6 f hf k (n - k)
    rw [Nat.add_sub_cancel' hk] at hH
    calc ∫ ω in {ω | T ω = k}, (μ[fun ω => f (X n ω / X k ω) | 𝓕 k]) ω ∂μ
        ≤ ∫ ω in {ω | T ω = k}, (∫ ω', f (X (n - k) ω') ∂μ) ∂μ := by
          refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (integrable_const _).integrableOn ?_
          rw [EventuallyLE, ae_restrict_iff' (𝓕.le k _ hS)]
          filter_upwards [hH, hTpos] with ω h1 h2 hω
          have hTk : T ω = k := hω
          apply h1
          have := h2 (by rw [hTk]; exact WithTop.natCast_ne_top k)
          rwa [p2627_sv_eq hTk] at this
      _ = μ.real {ω | T ω = k} * ∫ ω, f (X (n - k) ω) ∂μ := by
          rw [setIntegral_const, smul_eq_mul]
  have hdec : ({ω | T ω ≤ n}.indicator fun ω => f (X n ω / stoppedValue X T ω)) =
      fun ω => ∑ k ∈ Finset.range (n+1),
        {ω | T ω = k}.indicator (fun ω => f (X n ω / X k ω)) ω :=
    funext fun ω => p2627_indicator_le_eq_sum T (fun k ω => f (X n ω / X k ω)) n ω
  have hP : μ.real {ω | T ω ≤ n} = ∑ k ∈ Finset.range (n+1), μ.real {ω | T ω = k} := by
    have h1 : ({ω | T ω ≤ n}.indicator fun _ => (1 : ℝ)) =
        fun ω => ∑ k ∈ Finset.range (n+1), {ω | T ω = k}.indicator (fun _ => (1 : ℝ)) ω :=
      funext fun ω => p2627_indicator_le_eq_sum T (fun _ _ => (1 : ℝ)) n ω
    have h2 := congrArg (fun g => ∫ ω, g ω ∂μ) h1
    simp only at h2
    rw [integral_indicator_const _ (𝓕.le n _ (p2627_measurableSet_le hT n)),
      integral_finsetSum _ fun k _ =>
        (integrable_const _).indicator (𝓕.le k _ (p2627_measurableSet_eq hT k))] at h2
    simp only [smul_eq_mul, mul_one] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (𝓕.le k _ (p2627_measurableSet_eq hT k)), smul_eq_mul,
      mul_one]
  refine ⟨?_, ?_⟩
  · rw [hdec, integral_finsetSum _ fun k hk => (hgint k (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk))).indicator (𝓕.le k _ (p2627_measurableSet_eq hT k))]
    exact Finset.sum_le_sum fun k hk => hstep k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · rw [hP, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    exact (source_p2627_q6_jensen hmart hpos hX0 hc1 hc hf).2 n k
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

/-- Q6(i), lines 258–264: for `f` convex on `ℝ₊` and a stopping time `T` (possibly infinite)
with `X_T > 0` a.s. on `{T < ∞}`, for all `n`,
`E[f(X_n/X_T) 1_{T≤n}] ≤ P(T ≤ n) E[f(X_n)]` (both sides well defined). -/
theorem source_p2627_q6i (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (hH6 : P2627H6 μ 𝓕 X) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T)
    (hTpos : ∀ᵐ ω ∂μ, T ω ≠ ⊤ → 0 < stoppedValue X T ω) (n : ℕ) :
    Integrable ({ω | T ω ≤ n}.indicator fun ω => f (X n ω / stoppedValue X T ω)) μ ∧
    Integrable (fun ω => f (X n ω)) μ ∧
    ∫ ω, {ω | T ω ≤ n}.indicator (fun ω => f (X n ω / stoppedValue X T ω)) ω ∂μ ≤
      μ.real {ω | T ω ≤ n} * ∫ ω, f (X n ω) ∂μ := by
  obtain ⟨h1, h2⟩ := source_p2627_q6i_chain hmart hpos hX0 hc1 hc hH6 hf hT hTpos n
  exact ⟨(source_p2627_q6i_welldefined hmart hpos hc1 hc hf hT n).2,
    (source_p2627_q6_finite hmart hpos hX0 hc1 hc hf n).2.2, h1.trans h2⟩

/-! ### Question 6(ii) (lines 266–270) and its solution (lines 706–708) -/

omit [IsProbabilityMeasure μ] in
/-- Solution of Q6(ii), lines 706–708: `X_n ≤ λ` on `{T_λ > n}` and `X_{T_λ} ≤ cλ` a.s. on
`{T_λ ≤ n}`. -/
theorem source_p2627_q6ii_bounds (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    (∀ ω, (n : WithTop ℕ) < p2627T X r ω → X n ω ≤ r) ∧
    (∀ᵐ ω ∂μ, p2627T X r ω ≤ n → stoppedValue X (p2627T X r) ω ≤ c * r) := by
  refine ⟨fun ω h => (p2627T_spec X r ω).2.1 n h, ?_⟩
  filter_upwards [source_p2627_q4_bounds hX0 hc1 hc hr n] with ω h hle
  exact (h hle).2.2.2.2

/-- Q6(ii), lines 266–270: for `ε > 0`, `λ > 1` and all `n`,
`E[X_n^{1+ε}] ≤ λ^{1+ε} + (cλ)^{1+ε} E[(X_n/X_{T_λ})^{1+ε} 1_{T_λ ≤ n}]`. -/
theorem source_p2627_q6ii (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {ε : ℝ} (hε : 0 < ε) {r : ℝ}
    (hr : 1 < r) (n : ℕ) :
    ∫ ω, X n ω ^ (1 + ε) ∂μ ≤ r ^ (1 + ε) + (c * r) ^ (1 + ε) *
      ∫ ω, {ω | p2627T X r ω ≤ n}.indicator
        (fun ω => (X n ω / stoppedValue X (p2627T X r) ω) ^ (1 + ε)) ω ∂μ := by
  have hp : 1 ≤ 1 + ε := by linarith
  have hcvx := convexOn_rpow hp
  have hT := p2627T_isStoppingTime hmart r
  have hI1 := (source_p2627_q6_finite hmart hpos hX0 hc1 hc hcvx n).2.2
  have hI2 := (source_p2627_q6i_welldefined hmart hpos hc1 hc hcvx hT n).2
  obtain ⟨hb1, hb2⟩ := source_p2627_q6ii_bounds hX0 hc1 hc hr n
  have hr0 : 0 < r := by linarith
  have hcr : 0 ≤ c * r := by positivity
  have hpt : ∀ᵐ ω ∂μ, X n ω ^ (1 + ε) ≤ r ^ (1 + ε) + (c * r) ^ (1 + ε) *
      {ω | p2627T X r ω ≤ n}.indicator
        (fun ω => (X n ω / stoppedValue X (p2627T X r) ω) ^ (1 + ε)) ω := by
    filter_upwards [hb2] with ω hω
    by_cases h : p2627T X r ω ≤ n
    · simp only [Set.indicator, mem_ofPred_eq, h, ite_true]
      have htop : p2627T X r ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.natCast_ne_top n) h
      have hXT : r < stoppedValue X (p2627T X r) ω := (p2627T_spec X r ω).2.2.2 htop
      have hXT0 : 0 < stoppedValue X (p2627T X r) ω := by linarith
      have hq0 : 0 ≤ X n ω / stoppedValue X (p2627T X r) ω := div_nonneg (hpos n ω) hXT0.le
      have heq : X n ω = stoppedValue X (p2627T X r) ω *
          (X n ω / stoppedValue X (p2627T X r) ω) := by field_simp
      have h1 : X n ω ^ (1 + ε) ≤ (c * r) ^ (1 + ε) *
          (X n ω / stoppedValue X (p2627T X r) ω) ^ (1 + ε) := by
        conv_lhs => rw [heq]
        rw [Real.mul_rpow hXT0.le hq0]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hXT0.le (hω h) (by linarith)) (Real.rpow_nonneg hq0 _)
      have := Real.rpow_nonneg hr0.le (1 + ε)
      linarith
    · have h' : (n : WithTop ℕ) < p2627T X r ω := not_le.1 h
      simp only [Set.indicator, mem_ofPred_eq, h, ite_false, mul_zero, add_zero]
      exact Real.rpow_le_rpow (hpos n ω) (hb1 ω h') (by linarith)
  calc ∫ ω, X n ω ^ (1 + ε) ∂μ
      ≤ ∫ ω, (r ^ (1 + ε) + (c * r) ^ (1 + ε) *
          {ω | p2627T X r ω ≤ n}.indicator
            (fun ω => (X n ω / stoppedValue X (p2627T X r) ω) ^ (1 + ε)) ω) ∂μ :=
        integral_mono_ae hI1 ((integrable_const _).add (hI2.const_mul _)) hpt
    _ = _ := by
        rw [integral_add (integrable_const _) (hI2.const_mul _), integral_const_mul]
        simp

/-! ### Question 6(iii) (line 272) and its solution (lines 709–711) -/

theorem p2627T_le_subset_starInf (r : ℝ) (hr : 0 < r) (n : ℕ) :
    {ω | p2627T X r ω ≤ n} ⊆ {ω | ENNReal.ofReal r < p2627StarInf X ω} := by
  intro ω hω
  have h := (p2627T_le_iff X r n ω).1 hω
  obtain ⟨k, _, hk⟩ := ((source_partiel2526_doblog_notation X).2.2 n ω).2
  rw [← hk] at h
  show ENNReal.ofReal r < ⨆ j, ENNReal.ofReal (X j ω)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h)
    (le_iSup (fun j => ENNReal.ofReal (X j ω)) k)

/-- Q6(iii), line 272, with its solution lines 709–711 (apply (i) to `f(x) = x^{1+ε}`,
`T = T_λ`, and `P(T_λ ≤ n) ≤ P(X_∞^* > λ)`):
`E[X_n^{1+ε}] ≤ λ^{1+ε} + (cλ)^{1+ε} P(X_∞^* > λ) E[X_n^{1+ε}]`. -/
theorem source_p2627_q6iii (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (hH6 : P2627H6 μ 𝓕 X) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∫ ω, X n ω ^ (1 + ε) ∂μ ≤ r ^ (1 + ε) + (c * r) ^ (1 + ε) *
      μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} * ∫ ω, X n ω ^ (1 + ε) ∂μ := by
  have hp : 1 ≤ 1 + ε := by linarith
  have hcvx := convexOn_rpow hp
  have hT := p2627T_isStoppingTime hmart r
  have hr0 : 0 < r := by linarith
  have hTpos : ∀ᵐ ω ∂μ, p2627T X r ω ≠ ⊤ → 0 < stoppedValue X (p2627T X r) ω :=
    ae_of_all _ fun ω h => lt_trans hr0 ((p2627T_spec X r ω).2.2.2 h)
  have hii := source_p2627_q6ii hmart hpos hX0 hc1 hc hε hr n
  have hi := (source_p2627_q6i hmart hpos hX0 hc1 hc hH6 hcvx hT hTpos n).2.2
  have hP : μ.real {ω | p2627T X r ω ≤ n} ≤ μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} :=
    measureReal_mono (p2627T_le_subset_starInf r hr0 n)
  have hE : 0 ≤ ∫ ω, X n ω ^ (1 + ε) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (hpos n ω) _
  have hcr : 0 ≤ (c * r) ^ (1 + ε) := Real.rpow_nonneg (by positivity) _
  refine hii.trans ?_
  rw [mul_assoc]
  gcongr
  exact hi.trans (mul_le_mul_of_nonneg_right hP hE)

/-! ### Question 6(iv) (lines 273–274) and its solution (lines 712–725) -/

omit [IsProbabilityMeasure μ] in
theorem p2627StarInf_measurable (hmart : Martingale X 𝓕 μ) : Measurable (p2627StarInf X) :=
  Measurable.iSup fun k => ENNReal.measurable_ofReal.comp (p2627_meas hmart k)

/-- Solution of Q6(iv), lines 712–715: with `W = X_∞^*` and `E[W] < ∞`,
`λ P(W > λ) ≤ E[W 1_{W > λ}] → 0` as `λ → ∞`. -/
theorem source_p2627_q6iv_tail (hmart : Martingale X 𝓕 μ)
    (hW : ∫⁻ ω, p2627StarInf X ω ∂μ ≠ ∞) :
    (∀ r : ℝ, ENNReal.ofReal r * μ {ω | ENNReal.ofReal r < p2627StarInf X ω} ≤
      ∫⁻ ω in {ω | ENNReal.ofReal r < p2627StarInf X ω}, p2627StarInf X ω ∂μ) ∧
    Tendsto (fun r : ℝ => ∫⁻ ω in {ω | ENNReal.ofReal r < p2627StarInf X ω}, p2627StarInf X ω ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => ENNReal.ofReal r * μ {ω | ENNReal.ofReal r < p2627StarInf X ω})
      atTop (𝓝 0) := by
  have hWm := p2627StarInf_measurable hmart
  have hS : ∀ r : ℝ, MeasurableSet {ω | ENNReal.ofReal r < p2627StarInf X ω} := fun r =>
    measurableSet_lt measurable_const hWm
  have hmarkov : ∀ r : ℝ, ENNReal.ofReal r * μ {ω | ENNReal.ofReal r < p2627StarInf X ω} ≤
      ∫⁻ ω in {ω | ENNReal.ofReal r < p2627StarInf X ω}, p2627StarInf X ω ∂μ := by
    intro r
    rw [← setLIntegral_const]
    exact setLIntegral_mono hWm fun ω hω => le_of_lt hω
  have hlim : Tendsto (fun r : ℝ =>
      ∫⁻ ω in {ω | ENNReal.ofReal r < p2627StarInf X ω}, p2627StarInf X ω ∂μ) atTop (𝓝 0) := by
    simp_rw [← lintegral_indicator (hS _)]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (fun _ => (0 : ℝ≥0∞)) ω ∂μ := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence (p2627StarInf X)
      (Eventually.of_forall fun r => hWm.indicator (hS r))
      (Eventually.of_forall fun r => ae_of_all _ fun ω => Set.indicator_le_self _ _ ω) hW ?_
    filter_upwards [ae_lt_top hWm hW] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ((p2627StarInf X ω).toReal + 1)] with r hr
    have : ¬ (ENNReal.ofReal r < p2627StarInf X ω) := by
      rw [not_lt, ← ENNReal.ofReal_toReal hω.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simp [Set.indicator, this]
  refine ⟨hmarkov, hlim, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hmarkov

/-- Solution of Q6(iv), lines 717–720: one can choose `λ > 1` with `cλ P(W>λ) < 1`, and then,
for such a `λ`, `ε > 0` small enough that `α = (cλ)^{1+ε} P(W > λ) < 1`. -/
theorem source_p2627_q6iv_choice (hmart : Martingale X 𝓕 μ) {c : ℝ} (hc1 : 1 ≤ c)
    (hW : ∫⁻ ω, p2627StarInf X ω ∂μ ≠ ∞) :
    (∃ r : ℝ, 1 < r ∧ c * r * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} < 1) ∧
    (∀ r : ℝ, 1 < r → c * r * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} < 1 →
      ∃ ε : ℝ, 0 < ε ∧
        (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} < 1) := by
  refine ⟨?_, fun r hr hlt => ?_⟩
  · have ht := (source_p2627_q6iv_tail hmart hW).2.2
    have ht' := ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c)
    rw [mul_zero] at ht'
    obtain ⟨r, hr2, hr1⟩ := ((ht'.eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_gt_atTop (1 : ℝ))).exists
    refine ⟨r, hr1, ?_⟩
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by linarith)] at hr2
    rw [← mul_assoc] at hr2
    exact (ENNReal.ofReal_lt_one).1 hr2
  · set P := μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω}
    have hcr : 0 < c * r := by positivity
    have hcont : Continuous fun ε : ℝ => (c * r) ^ (1 + ε) * P :=
      (continuous_const.rpow (continuous_const.add continuous_id)
        fun _ => Or.inl hcr.ne').mul continuous_const
    have h0 : (fun ε : ℝ => (c * r) ^ (1 + ε) * P) 0 < 1 := by
      simp only [add_zero, Real.rpow_one]; exact hlt
    have hev := (hcont.tendsto 0).eventually (gt_mem_nhds h0)
    obtain ⟨ε, h1, h2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    exact ⟨ε, h2, h1⟩

/-- Q6(iv)a, line 273: if `E[X_∞^*] < ∞`, there are `λ > 1` and `ε > 0` with
`(cλ)^{1+ε} P(X_∞^* > λ) < 1`. -/
theorem source_p2627_q6iv_exists (hmart : Martingale X 𝓕 μ) {c : ℝ} (hc1 : 1 ≤ c)
    (hW : ∫⁻ ω, p2627StarInf X ω ∂μ ≠ ∞) :
    ∃ r : ℝ, 1 < r ∧ ∃ ε : ℝ, 0 < ε ∧
      (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} < 1 := by
  obtain ⟨h1, h2⟩ := source_p2627_q6iv_choice hmart hc1 hW
  obtain ⟨r, hr, hlt⟩ := h1
  exact ⟨r, hr, h2 r hr hlt⟩

/-- Solution of Q6(iv), lines 721–725: since `X_n ≤ c^n`, each moment `E[X_n^{1+ε}]` is finite;
rearranging (iii), `sup_n E[X_n^{1+ε}] ≤ λ^{1+ε}/(1-α) < ∞`. -/
theorem source_p2627_q6iv_bound (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (hH6 : P2627H6 μ 𝓕 X) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr : 1 < r)
    (hα : (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω} < 1) :
    (∀ n, ∀ᵐ ω ∂μ, X n ω ≤ c ^ n) ∧
    (∀ n, Integrable (fun ω => X n ω ^ (1 + ε)) μ) ∧
    (∀ n, ∫ ω, X n ω ^ (1 + ε) ∂μ ≤ r ^ (1 + ε) /
      (1 - (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω})) ∧
    BddAbove (Set.range fun n => ∫ ω, X n ω ^ (1 + ε) ∂μ) ∧
    (⨆ n, ∫ ω, X n ω ^ (1 + ε) ∂μ) ≤ r ^ (1 + ε) /
      (1 - (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω}) := by
  have hbd := p2627_ae_bound hX0 hc1 hc
  have hcvx := convexOn_rpow (show (1 : ℝ) ≤ 1 + ε by linarith)
  have hb : ∀ n, ∫ ω, X n ω ^ (1 + ε) ∂μ ≤ r ^ (1 + ε) /
      (1 - (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω}) := by
    intro n
    have h := source_p2627_q6iii hmart hpos hX0 hc1 hc hH6 hε hr n
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact ⟨fun n => by filter_upwards [hbd] with ω h; exact h n,
    fun n => (source_p2627_q6_finite hmart hpos hX0 hc1 hc hcvx n).2.2, hb,
    ⟨_, Set.forall_mem_range.2 hb⟩, ciSup_le hb⟩

/-- Q6, lines 255–256 and 273–274 (goal of Q6): under the hypotheses of Q4 and Q6, if
`E[X_∞^*] < ∞`, the martingale `(X_n)_{n≥1}` is bounded in `L^p` for some `p > 1`
(each `X_n ∈ L^p`, and `sup_{n ≥ 1} E|X_n|^p < ∞`). -/
theorem source_p2627_q6 (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (hH6 : P2627H6 μ 𝓕 X)
    (hW : ∫⁻ ω, p2627StarInf X ω ∂μ ≠ ∞) :
    ∃ p : ℝ, 1 < p ∧ (∀ n ≥ 1, MemLp (X n) (ENNReal.ofReal p) μ) ∧
      ∃ C : ℝ, ∀ n ≥ 1, ∫ ω, |X n ω| ^ p ∂μ ≤ C := by
  obtain ⟨r, hr, ε, hε, hα⟩ := source_p2627_q6iv_exists hmart hc1 hW
  obtain ⟨hbd, _, hb, _, _⟩ := source_p2627_q6iv_bound hmart hpos hX0 hc1 hc hH6 hε hr hα
  refine ⟨1 + ε, by linarith, fun n _ => ?_, r ^ (1 + ε) /
    (1 - (c * r) ^ (1 + ε) * μ.real {ω | ENNReal.ofReal r < p2627StarInf X ω}), fun n _ => ?_⟩
  · refine MemLp.of_bound (p2627_meas hmart n).aestronglyMeasurable (c ^ n) ?_
    filter_upwards [hbd n] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos n ω)]; exact h
  · simp_rw [abs_of_nonneg (hpos n _)]
    exact hb n

end Model

/-- Joint satisfiability of all the hypotheses of the exercise (constant martingale `X ≡ 1`,
`c = 1`, `E[X_∞^*] = 1`). -/
theorem p2627_hypotheses_satisfiable {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0) :
    let X : ℕ → Ω → ℝ := fun _ _ => 1
    Martingale X 𝓕 μ ∧ (∀ n ω, 0 ≤ X n ω) ∧ X 0 =ᵐ[μ] 1 ∧
      (∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ 1 * X (n - 1) ω) ∧ P2627H6 μ 𝓕 X ∧
      ∫⁻ ω, p2627StarInf X ω ∂μ ≠ ∞ := by
  intro X
  refine ⟨martingale_const 𝓕 μ 1, fun _ _ => zero_le_one, ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ _ _ => by simp [X], fun f _ k l => ae_of_all _ fun ω _ => ?_, ?_⟩
  · simp only [X, div_one]
    rw [condExp_const (𝓕.le k)]
    simp
  · simp [p2627StarInf, X]

end
end ProSto.Exams.P2627Ex4
