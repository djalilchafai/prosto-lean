import ProSto.Basics.StableLevyAlmostEverywhereContinuousMapping
import ProSto.Basics.SourceConvergenceModeDefinitions
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Test classes for convergence in law, `ch-rappels.tex` lines 186–222

Convergence in law of real random variables (Mathlib's `TendstoInDistribution`,
whose bounded-continuous-test form is `source_law_convergence_definition`) is
characterized by each of the parametric or non-parametric test classes listed in
the course: smooth compactly supported functions, trigonometric functions
(characteristic functions), indicators `1_{(-∞,x]}` at continuity points of the
limiting distribution function, decreasing exponentials for almost surely
nonnegative variables (Laplace transforms), geometric functions `s^·`, `s ∈ [0,1]`,
for integer valued variables (generating functions), and polynomials when all
laws are carried by a common compact interval. Bounded measurable tests are too
many: a counterexample is given.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem source_law_convergence_iff_characteristic
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z Q) :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ t : ℝ, Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * t * X n ω) ∂P) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * t * Z ω) ∂Q)) := by
  rw [tendstoInDistribution_iff_tendsto_charFun hX hZ]
  have he (ρ : Measure ℝ) (t : ℝ) :
      charFun ρ t = ∫ x, Complex.exp (Complex.I * t * x) ∂ρ := by
    rw [charFun_apply_real]
    congr 1
    funext x
    ring_nf
  have hc (t : ℝ) : Continuous fun x : ℝ => Complex.exp (Complex.I * t * x) := by fun_prop
  simp only [he, integral_map (hX _) (hc _).aestronglyMeasurable,
    integral_map hZ (hc _).aestronglyMeasurable]

theorem source_law_convergence_iff_cdf
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ x : ℝ, ContinuousAt (fun y => Q.real {ω | Z ω ≤ y}) x →
        Tendsto (fun n => P.real {ω | X n ω ≤ x}) atTop (𝓝 (Q.real {ω | Z ω ≤ x})) := by
  set F : ℝ → ℝ := fun y => Q.real {ω | Z ω ≤ y} with hFdef
  have hFmap (y : ℝ) : F y = (Q.map Z).real (Iic y) := by
    rw [map_measureReal_apply hZ measurableSet_Iic]; rfl
  have hGmap (n : ℕ) (y : ℝ) : P.real {ω | X n ω ≤ y} = (P.map (X n)).real (Iic y) := by
    rw [map_measureReal_apply (hX n) measurableSet_Iic]; rfl
  have hmono : Monotone F := fun a b hab =>
    measureReal_mono (fun ω (h : Z ω ≤ a) => show Z ω ≤ b from h.trans hab)
  have hIoc (μ : Measure ℝ) [IsFiniteMeasure μ] {l u : ℝ} (hlu : l ≤ u) :
      μ.real (Ioc l u) = μ.real (Iic u) - μ.real (Iic l) := by
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr hlu) measurableSet_Iic]
  have hatom (x : ℝ) (hx : ContinuousAt F x) : (Q.map Z) {x} = 0 := by
    have hle : ∀ δ > 0, (Q.map Z).real {x} ≤ F x - F (x - δ) := by
      intro δ hδ
      rw [hFmap, hFmap, ← hIoc _ (by linarith)]
      refine measureReal_mono (fun y hy => ?_)
      rw [mem_singleton_iff] at hy
      subst hy
      exact ⟨by linarith, le_rfl⟩
    have hsub : Tendsto (fun δ : ℝ => x - δ) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun δ : ℝ => x - δ) (𝓝 0) (𝓝 (x - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun δ => F x - F (x - δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := F x)).sub (hx.tendsto.comp hsub)
    have h0 : (Q.map Z).real {x} ≤ 0 :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hle δ hδ)
    have h00 : (Q.map Z).real {x} = 0 := le_antisymm h0 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h00
  constructor
  · intro h x hx
    have hfr : (Q.map Z) (frontier (Iic x)) = 0 := by rw [frontier_Iic]; exact hatom x hx
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
      (E := Iic x) hfr
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top (Q.map Z) _)).comp h1
    have e1 : Q.real {ω | Z ω ≤ x} = (Q.map Z).real (Iic x) := hFmap x
    rw [e1]
    simp only [hGmap, measureReal_def]
    exact h2
  · intro h
    refine ⟨fun n => (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
    let S : Set (Set ℝ) :=
      {s | ∃ l u, l < u ∧ ContinuousAt F l ∧ ContinuousAt F u ∧ s = Ioc l u}
    have hS : IsPiSystem S := by
      rintro _ ⟨l, u, hlu, hl, hu, rfl⟩ _ ⟨l', u', hlu', hl', hu', rfl⟩ hne
      rw [Ioc_inter_Ioc] at hne ⊢
      refine ⟨l ⊔ l', u ⊓ u', nonempty_Ioc.mp hne, ?_, ?_, rfl⟩
      · rcases le_total l l' with h | h
        · rwa [sup_eq_right.mpr h]
        · rwa [sup_eq_left.mpr h]
      · rcases le_total u u' with h | h
        · rwa [inf_eq_left.mpr h]
        · rwa [inf_eq_right.mpr h]
    have hdense : Dense {x | ContinuousAt F x} := by
      have := (hmono.countable_not_continuousAt).dense_compl ℝ
      simpa [compl_ofPred] using this
    apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro _ ⟨l, u, -, -, -, rfl⟩
      exact measurableSet_Ioc
    · intro U hU x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨l, hl, hlx⟩ := hdense.exists_between (show x - ε < x by linarith)
      obtain ⟨u, hu, hxu⟩ := hdense.exists_between (show x < x + ε by linarith)
      refine ⟨Ioc l u, ⟨l, u, hlx.2.trans hxu.1, hl, hu, rfl⟩, Ioc_mem_nhds hlx.2 hxu.1, ?_⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy.1, hlx.1], by linarith [hy.2, hxu.2]⟩
    · rintro _ ⟨l, u, hlu, hl, hu, rfl⟩
      have hr : Tendsto (fun n => (P.map (X n)).real (Ioc l u)) atTop
          (𝓝 ((Q.map Z).real (Ioc l u))) := by
        simp only [hIoc _ hlu.le, ← hGmap, ← hFmap]
        exact (h u hu).sub (h l hl)
      have hE : Tendsto (fun n => (P.map (X n)) (Ioc l u)) atTop (𝓝 ((Q.map Z) (Ioc l u))) :=
        (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P.map (X n)) _)
          (measure_ne_top (Q.map Z) _)).mp hr
      exact (ENNReal.tendsto_toNNReal (measure_ne_top (Q.map Z) _)).comp hE

private lemma clamp_abs_le (K x : ℝ) : |max (-K) (min x K)| ≤ |K| := by
  refine abs_le.mpr ⟨?_, max_le (neg_le_abs K) ((min_le_right _ _).trans (le_abs_self K))⟩
  exact (neg_le_neg (le_abs_self K)).trans (le_max_left _ _) |>.trans' le_rfl

private lemma clamp_eq {K x : ℝ} (hx : |x| ≤ K) : max (-K) (min x K) = x := by
  rw [min_eq_left (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

private lemma integrable_pow_of_bound {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ)
    [IsProbabilityMeasure ρ] (Y : Θ → ℝ) (hY : Measurable Y) {K : ℝ}
    (hYK : ∀ᵐ ω ∂ρ, |Y ω| ≤ K) (c : ℝ) (i : ℕ) :
    Integrable (fun ω => c * Y ω ^ i) ρ := by
  refine Integrable.of_bound (by fun_prop) (|c| * K ^ i) ?_
  filter_upwards [hYK] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr

private lemma integral_poly_eq {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ)
    [IsProbabilityMeasure ρ] (Y : Θ → ℝ) (hY : Measurable Y) {K : ℝ}
    (hYK : ∀ᵐ ω ∂ρ, |Y ω| ≤ K) (p : Polynomial ℝ) :
    ∫ ω, p.eval (Y ω) ∂ρ =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ ω, Y ω ^ i ∂ρ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ => integrable_pow_of_bound ρ Y hY hYK _ i]
  simp_rw [integral_const_mul]

private lemma abs_integral_sub_poly_le {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ)
    [IsProbabilityMeasure ρ] (Y : Θ → ℝ) (hY : Measurable Y) {K : ℝ}
    (hYK' : ∀ᵐ ω ∂ρ, |Y ω| ≤ K)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (p : Polynomial ℝ) {η : ℝ} (hp : ∀ x ∈ Icc (-K) K, |p.eval x - f x| < η) :
    |∫ ω, f (Y ω) ∂ρ - ∫ ω, p.eval (Y ω) ∂ρ| ≤ η := by
  have hfi : Integrable (fun ω => f (Y ω)) ρ := by
    refine Integrable.of_bound (by fun_prop) C (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hC _
  have hpi : Integrable (fun ω => p.eval (Y ω)) ρ := by
    refine Integrable.of_bound (by fun_prop) (C + η) ?_
    filter_upwards [hYK'] with ω hω
    have h1 := hp (Y ω) (abs_le.mp hω)
    rw [Real.norm_eq_abs]
    have h2 := abs_sub_abs_le_abs_sub (p.eval (Y ω)) (f (Y ω))
    linarith [hC (Y ω)]
  rw [← integral_sub hfi hpi]
  have := norm_integral_le_of_norm_le_const (μ := ρ) (C := η)
    (f := fun ω => f (Y ω) - p.eval (Y ω)) (by
      filter_upwards [hYK'] with ω hω
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp (Y ω) (abs_le.mp hω)).le)
  simpa [Real.norm_eq_abs] using this

/-- If all the laws are carried by the same compact interval `[-K,K]`, the
polynomial test functions characterize convergence in law. -/
theorem source_law_convergence_iff_moments_of_common_compact
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) {K : ℝ}
    (hXK : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ K) (hZK : ∀ᵐ ω ∂Q, |Z ω| ≤ K) :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ k : ℕ, Tendsto (fun n => ∫ ω, X n ω ^ k ∂P) atTop (𝓝 (∫ ω, Z ω ^ k ∂Q)) := by
  rw [(source_law_convergence_definition P Q X Z (fun n => (hX n).aemeasurable)
    hZ.aemeasurable).1]
  constructor
  · intro h k
    have hb : ∀ x, |(max (-K) (min x K)) ^ k| ≤ |K| ^ k := fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (clamp_abs_le K x) k
    have := h (fun x => (max (-K) (min x K)) ^ k) (by fun_prop) ⟨_, hb⟩
    have e1 (n : ℕ) : ∫ ω, (max (-K) (min (X n ω) K)) ^ k ∂P = ∫ ω, X n ω ^ k ∂P :=
      integral_congr_ae (by filter_upwards [hXK n] with ω hω; rw [clamp_eq hω])
    have e2 : ∫ ω, (max (-K) (min (Z ω) K)) ^ k ∂Q = ∫ ω, Z ω ^ k ∂Q :=
      integral_congr_ae (by filter_upwards [hZK] with ω hω; rw [clamp_eq hω])
    simpa only [e1, e2] using this
  · intro h f hf ⟨C, hC⟩
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-K) K f hf.continuousOn
      (δ / 3) (by linarith)
    have hpoly : Tendsto (fun n => ∫ ω, p.eval (X n ω) ∂P) atTop
        (𝓝 (∫ ω, p.eval (Z ω) ∂Q)) := by
      simp only [fun n => integral_poly_eq P (X n) (hX n) (hXK n) p,
        integral_poly_eq Q Z hZ hZK p]
      exact tendsto_finsetSum _ fun i _ => (h i).const_mul _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpoly (δ / 3) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := abs_integral_sub_poly_le P (X n) (hX n) (hXK n)
      f hf C hC p hp
    have h3 := abs_integral_sub_poly_le Q Z hZ hZK f hf C hC p hp
    have h2 := hN n hn
    rw [Real.dist_eq] at h2 ⊢
    have t1 := abs_sub_le (∫ ω, f (X n ω) ∂P) (∫ ω, p.eval (X n ω) ∂P) (∫ ω, f (Z ω) ∂Q)
    have t2 := abs_sub_le (∫ ω, p.eval (X n ω) ∂P) (∫ ω, p.eval (Z ω) ∂Q) (∫ ω, f (Z ω) ∂Q)
    rw [abs_sub_comm] at h3
    linarith

/-- Laplace transforms characterize convergence in law of almost surely
nonnegative random variables. -/
theorem source_law_convergence_iff_laplace
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hXpos : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω) (hZpos : ∀ᵐ ω ∂Q, 0 ≤ Z ω) :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => ∫ ω, Real.exp (-t * X n ω) ∂P) atTop
        (𝓝 (∫ ω, Real.exp (-t * Z ω) ∂Q)) := by
  constructor
  · intro h t ht
    rw [(source_law_convergence_definition P Q X Z (fun n => (hX n).aemeasurable)
      hZ.aemeasurable).1] at h
    have hb : ∀ x : ℝ, |Real.exp (-t * max x 0)| ≤ 1 := fun x => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have := le_max_right x 0
      nlinarith
    have := h (fun x => Real.exp (-t * max x 0)) (by fun_prop) ⟨1, hb⟩
    have e1 (n : ℕ) : ∫ ω, Real.exp (-t * max (X n ω) 0) ∂P = ∫ ω, Real.exp (-t * X n ω) ∂P :=
      integral_congr_ae (by filter_upwards [hXpos n] with ω hω; rw [max_eq_left hω])
    have e2 : ∫ ω, Real.exp (-t * max (Z ω) 0) ∂Q = ∫ ω, Real.exp (-t * Z ω) ∂Q :=
      integral_congr_ae (by filter_upwards [hZpos] with ω hω; rw [max_eq_left hω])
    simpa only [e1, e2] using this
  · intro h
    let Y : ℕ → Ω → ℝ := fun n ω => Real.exp (-X n ω)
    let W : Ω' → ℝ := fun ω => Real.exp (-Z ω)
    have hbound (x : ℝ) (hx : 0 ≤ x) : |Real.exp (-x)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
    have hYK (n : ℕ) : ∀ᵐ ω ∂P, |Y n ω| ≤ 1 := by
      filter_upwards [hXpos n] with ω hω using hbound _ hω
    have hWK : ∀ᵐ ω ∂Q, |W ω| ≤ 1 := by
      filter_upwards [hZpos] with ω hω using hbound _ hω
    have hpow (x : ℝ) (k : ℕ) : Real.exp (-x) ^ k = Real.exp (-(k : ℝ) * x) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hYW : TendstoInDistribution Y atTop W (fun _ => P) Q := by
      rw [source_law_convergence_iff_moments_of_common_compact P Q Y W
        (fun n => (hX n).neg.exp) hZ.neg.exp hYK hWK]
      intro k
      simp only [Y, W, hpow]
      exact h k (Nat.cast_nonneg k)
    have hc : ∀ᵐ ξ ∂Q, ContinuousAt (fun y => -Real.log y) (W ξ) :=
      ae_of_all _ fun ξ => (Real.continuousAt_log (Real.exp_pos _).ne').neg
    have hlog := stableLevy_tendstoInDistribution_ae_continuous_comp (fun _ => P) Q Y W hYW
      (fun y => -Real.log y) Real.measurable_log.neg hc
    have e1 : (fun n => (fun y => -Real.log y) ∘ Y n) = X := by
      funext n ω
      simp [Y]
    have e2 : (fun y => -Real.log y) ∘ W = Z := by
      funext ω
      simp [W]
    rwa [e1, e2] at hlog

private lemma exists_bounded_continuous_eq_pow {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ ∀ m : ℕ, f m = s ^ m := by
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    refine ⟨fun x => max 0 (1 - |x|), by fun_prop, ⟨1, fun x => ?_⟩, fun m => ?_⟩
    · rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg x])
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [zero_pow hm.ne']
        change max 0 (1 - |(m : ℝ)|) = 0
        rw [Nat.abs_cast]
        exact max_eq_left (by linarith)
  · refine ⟨fun x => s ^ (max x 0), ?_, ⟨1, fun x => ?_⟩, fun m => ?_⟩
    · exact continuous_const.rpow (by fun_prop) (fun _ => Or.inl hpos.ne')
    · rw [abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact Real.rpow_le_one hs.1 hs.2 (le_max_right _ _)
    · simp only [max_eq_left (Nat.cast_nonneg m), Real.rpow_natCast]

/-- Generating functions on `[0,1]` characterize convergence in law of
integer valued random variables. -/
theorem source_law_convergence_iff_generating_function
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (N : ℕ → Ω → ℕ) (M : Ω' → ℕ) (hN : ∀ n, Measurable (N n)) (hM : Measurable M) :
    TendstoInDistribution (fun n ω => (N n ω : ℝ)) atTop (fun ω => (M ω : ℝ)) (fun _ => P) Q ↔
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n => ∫ ω, s ^ N n ω ∂P) atTop
        (𝓝 (∫ ω, s ^ M ω ∂Q)) := by
  have hXm (n : ℕ) : Measurable (fun ω => (N n ω : ℝ)) := measurable_from_nat.comp (hN n)
  have hZm : Measurable (fun ω => (M ω : ℝ)) := measurable_from_nat.comp hM
  constructor
  · intro h s hs
    rw [(source_law_convergence_definition P Q _ _ (fun n => (hXm n).aemeasurable)
      hZm.aemeasurable).1] at h
    obtain ⟨f, hf, hb, hfm⟩ := exists_bounded_continuous_eq_pow hs
    simpa only [hfm] using h f hf hb
  · intro h
    rw [source_law_convergence_iff_laplace P Q _ _ hXm hZm
      (fun n => ae_of_all _ fun ω => Nat.cast_nonneg _) (ae_of_all _ fun ω => Nat.cast_nonneg _)]
    intro t ht
    have hs : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have e (m : ℕ) : Real.exp (-t * m) = Real.exp (-t) ^ m := by
      rw [← Real.exp_nat_mul]; ring_nf
    simpa only [e] using h _ hs

/-- Bounded measurable test functions are too many: `1/(n+1) → 0` in law, but the
indicator of `{0}` has expectations `0` along the sequence and `1` at the limit. -/
theorem source_bounded_measurable_tests_too_large :
    ∃ (X : ℕ → Unit → ℝ) (f : ℝ → ℝ), Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      TendstoInDistribution X atTop (fun _ => (0 : ℝ)) (fun _ => Measure.dirac ())
        (Measure.dirac ()) ∧
      (∀ n, ∫ ω, f (X n ω) ∂(Measure.dirac ()) = 0) ∧ ∫ _ω, f 0 ∂(Measure.dirac ()) = 1 := by
  let X : ℕ → Unit → ℝ := fun n _ => 1 / ((n : ℝ) + 1)
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator 1
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  refine ⟨X, f, hf, fun x => ?_, ?_, fun n => ?_, ?_⟩
  · by_cases hx : x = 0 <;> simp [f, hx]
  · refine tendstoInDistribution_of_ae_tendsto (fun n => measurable_const.aemeasurable)
      measurable_const.aemeasurable (ae_of_all _ fun _ => ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hne : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [integral_dirac]
    exact indicator_of_notMem (show X n () ∉ ({0} : Set ℝ) from hne) _
  · simp [f]

section SmoothTests

open scoped ContDiff


/-- Constants plus smooth compactly supported functions, as bounded continuous functions. -/
def sourceSmoothCompactAlgebra : StarSubalgebra ℝ (ℝ →ᵇ ℝ) where
  carrier := {g | ∃ c : ℝ, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, g x = c + φ x}
  mul_mem' := by
    rintro a b ⟨c, φ, hφ, hφc, ha⟩ ⟨d, ψ, hψ, hψc, hb⟩
    refine ⟨c * d, fun x => c * ψ x + d * φ x + φ x * ψ x, ?_, ?_, fun x => ?_⟩
    · exact ((contDiff_const.mul hψ).add (contDiff_const.mul hφ)).add (hφ.mul hψ)
    · have h1 : HasCompactSupport (fun x => c * ψ x) := hψc.mul_left (f := fun _ => c)
      have h2 : HasCompactSupport (fun x => d * φ x) := hφc.mul_left (f := fun _ => d)
      have h3 : HasCompactSupport (fun x => φ x * ψ x) := hψc.mul_left (f := φ)
      exact (h1.add h2).add h3
    · simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, ha, hb]
      ring
  one_mem' := ⟨1, 0, contDiff_const, HasCompactSupport.zero, fun x => by simp⟩
  add_mem' := by
    rintro a b ⟨c, φ, hφ, hφc, ha⟩ ⟨d, ψ, hψ, hψc, hb⟩
    refine ⟨c + d, φ + ψ, hφ.add hψ, hφc.add hψc, fun x => ?_⟩
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, ha, hb]
    ring
  zero_mem' := ⟨0, 0, contDiff_const, HasCompactSupport.zero, fun x => by simp⟩
  algebraMap_mem' r := ⟨r, 0, contDiff_const, HasCompactSupport.zero, fun x => by simp⟩
  star_mem' := by
    intro a ha
    simpa using ha

theorem sourceSmoothCompactAlgebra_separatesPoints :
    (sourceSmoothCompactAlgebra.map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  have hd : 0 < dist y x := dist_pos.mpr hxy.symm
  let b : ContDiffBump x := ⟨dist y x / 4, dist y x / 2, by positivity, by linarith⟩
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup b b.continuous 1
    (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one)
  have hg : g ∈ sourceSmoothCompactAlgebra :=
    ⟨0, b, b.contDiff, b.hasCompactSupport, fun z => by simp [g]⟩
  refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ g,
    StarSubalgebra.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
  have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have h0 : b y = 0 := b.zero_of_le_dist (by change dist y x / 2 ≤ dist y x; linarith)
  simp [g, h1, h0]

private lemma bump_mass_bounds (r : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (b : ContDiffBump (0 : ℝ)) (hin : b.rIn = r - 1) (hout : b.rOut = r) :
    ρ.real {x | r < ‖x‖} ≤ 1 - ∫ x, b x ∂ρ ∧ 1 - ∫ x, b x ∂ρ ≤ ρ.real {x | r - 1 < ‖x‖} := by
  have hbi : Integrable (fun x => b x) ρ :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have h1 : 1 - ∫ x, b x ∂ρ = ∫ x, (1 - b x) ∂ρ := by
    rw [integral_sub (integrable_const 1) hbi]; simp
  have hm (s : ℝ) : MeasurableSet {x : ℝ | s < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hint (s : ℝ) : ρ.real {x : ℝ | s < ‖x‖} = ∫ x, ({x : ℝ | s < ‖x‖}.indicator 1 x) ∂ρ :=
    (integral_indicator_one (hm s)).symm
  rw [h1, hint, hint]
  constructor
  · refine integral_mono ((integrable_const 1).indicator (hm r)) ((integrable_const 1).sub hbi)
      fun x => ?_
    by_cases hx : r < ‖x‖
    · have : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right, hout]; exact hx.le)
      rw [indicator_of_mem (show x ∈ {x : ℝ | r < ‖x‖} from hx), this]
      simp
    · rw [indicator_of_notMem (show x ∉ {x : ℝ | r < ‖x‖} from hx)]
      linarith [b.le_one (x := x)]
  · refine integral_mono ((integrable_const 1).sub hbi)
      ((integrable_const 1).indicator (hm (r - 1))) fun x => ?_
    by_cases hx : r - 1 < ‖x‖
    · rw [indicator_of_mem (show x ∈ {x : ℝ | r - 1 < ‖x‖} from hx)]
      simp only [Pi.one_apply]
      linarith [b.nonneg (x := x)]
    · have : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, hin]; exact not_lt.mp hx)
      rw [indicator_of_notMem (show x ∉ {x : ℝ | r - 1 < ‖x‖} from hx), this]
      simp

theorem source_tight_of_smooth_compact_tests (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x ∂(μ n)) atTop (𝓝 (∫ x, φ x ∂ν))) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  have hν : Tendsto (fun r : ℝ => ν {x | r < ‖x‖}) atTop (𝓝 0) := by
    simpa using tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := ν))
  have key (r : ℝ) (hr : 2 ≤ r) :
      limsup (fun n => μ n {x | r < ‖x‖}) atTop ≤ ν {x | r - 1 < ‖x‖} := by
    let b : ContDiffBump (0 : ℝ) := ⟨r - 1, r, by linarith, by linarith⟩
    have hb := h b b.contDiff b.hasCompactSupport
    have hlim : Tendsto (fun n => ENNReal.ofReal (1 - ∫ x, b x ∂(μ n))) atTop
        (𝓝 (ENNReal.ofReal (1 - ∫ x, b x ∂ν))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hb)
    calc limsup (fun n => μ n {x | r < ‖x‖}) atTop
        ≤ limsup (fun n => ENNReal.ofReal (1 - ∫ x, b x ∂(μ n))) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (bump_mass_bounds r (μ n) b rfl rfl).1
      _ = ENNReal.ofReal (1 - ∫ x, b x ∂ν) := hlim.limsup_eq
      _ ≤ ν {x | r - 1 < ‖x‖} := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (bump_mass_bounds r ν b rfl rfl).2
  have hshift : Tendsto (fun r : ℝ => r - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c + 1, fun a ha => by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hν.comp hshift)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with r hr using key r hr

/-- Smooth compactly supported test functions characterize convergence in law. -/
theorem source_law_convergence_iff_smooth_compact_tests {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω')
    [IsProbabilityMeasure Q] (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, AEMeasurable (X n) P)
    (hZ : AEMeasurable Z Q) :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun n => ∫ w, φ (X n w) ∂P) atTop (𝓝 (∫ w, φ (Z w) ∂Q)) := by
  constructor
  · intro h φ hφ hφc
    rw [(source_law_convergence_definition P Q X Z hX hZ).1] at h
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    exact h φ hφ.continuous ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC x⟩
  · intro h
    have hmap (Y : ℕ → Ω → ℝ) (hY : ∀ n, AEMeasurable (Y n) P) (φ : ℝ → ℝ)
        (hφ : Continuous φ) (n : ℕ) :
        ∫ x, φ x ∂(P.map (Y n)) = ∫ w, φ (Y n w) ∂P :=
      integral_map (hY n) hφ.aestronglyMeasurable
    have hmapZ (φ : ℝ → ℝ) (hφ : Continuous φ) : ∫ x, φ x ∂(Q.map Z) = ∫ w, φ (Z w) ∂Q :=
      integral_map hZ hφ.aestronglyMeasurable
    have hlaw (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
        Tendsto (fun n => ∫ x, φ x ∂(P.map (X n))) atTop (𝓝 (∫ x, φ x ∂(Q.map Z))) := by
      simp only [hmap X hX φ hφ.continuous, hmapZ φ hφ.continuous]
      exact h φ hφ hφc
    refine ⟨hX, hZ, ?_⟩
    have htight := source_tight_of_smooth_compact_tests (fun n => P.map (X n)) (Q.map Z) hlaw
    refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ ?_
      sourceSmoothCompactAlgebra_separatesPoints ?_
    · convert htight using 1
      ext ρ
      simp [eq_comm]
    · rintro g ⟨c, φ, hφ, hφc, hg⟩
      have hφi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          ∫ x, g x ∂ρ = c + ∫ x, φ x ∂ρ := by
        simp only [hg]
        rw [integral_add (integrable_const c)
          (hφ.continuous.integrable_of_hasCompactSupport hφc)]
        simp
      simp only [ProbabilityMeasure.coe_mk, hφi]
      exact tendsto_const_nhds.add (hlaw φ hφ hφc)

end SmoothTests

end ProSto.Basics
