import ProSto.Basics.DeltaMethodFirstOrderAssembly
import Mathlib.Analysis.Calculus.Taylor

/-!
# The Taylor expansion used in the higher-order delta method

Source: `ch-rappels.tex`, theorem `delta`, lines 634–655. This module
formalizes the deterministic Taylor step in the same form used by the notes:
when derivatives of orders 1 through m−1 vanish at b, the degree-m Taylor
polynomial consists only of its constant and degree-m terms, and the remainder
is little-o of `(x-b)^m`. The probabilistic passage from this expansion to the
stated convergence in law is not included here.
-/

open Filter Topology
open MeasureTheory

namespace ProSto.Basics

/-- Under the vanishing assumptions in the notes, the Taylor polynomial of
degree `m` at `b` has only its constant and degree-`m` terms. -/
theorem higherOrderTaylorPolynomial_eq
    {f : ℝ → ℝ} (m : ℕ) (hm : 1 ≤ m) (b x : ℝ)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < m → iteratedDeriv k f b = 0) :
    taylorWithinEval f m Set.univ b x =
      f b + (iteratedDeriv m f b / (m.factorial : ℝ)) * (x - b) ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hzeroPoly : ∀ q : ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ q → iteratedDeriv k f b = 0) →
        taylorWithinEval f q Set.univ b x = f b := by
    intro q
    induction q with
    | zero => intro; simp
    | succ p ih =>
      intro hz
      rw [taylorWithinEval_succ, ih (fun k hk₁ hkp => hz k hk₁ (by omega))]
      have hlast := hz (p + 1) (by omega) (by omega)
      rw [iteratedDerivWithin_univ]
      simp [hlast]
  rw [taylorWithinEval_succ]
  have hbase : taylorWithinEval f n Set.univ b x = f b := by
    apply hzeroPoly n
    intro k hk₁ hkn
    exact hvanish k hk₁ (by omega)
  rw [hbase]
  rw [iteratedDerivWithin_univ]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    smul_eq_mul]
  rw [pow_succ]
  simp only [Nat.succ_eq_add_one]
  ring_nf

/-- Taylor's theorem in Peano form, with the polynomial simplified using the
source's vanishing-derivative assumptions. -/
theorem higherOrderTaylor_tendsto
    {f : ℝ → ℝ} (m : ℕ) (hm : 1 ≤ m) (b : ℝ)
    (hf : ContDiff ℝ m f)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < m → iteratedDeriv k f b = 0) :
    Tendsto (fun x : ℝ =>
      (f x - (f b + (iteratedDeriv m f b / (m.factorial : ℝ)) * (x - b) ^ m)) /
        (x - b) ^ m) (𝓝 b) (𝓝 0) := by
  have hTaylor := Real.taylor_tendsto (s := Set.univ) (x₀ := b) (n := m)
    (convex_univ : Convex ℝ (Set.univ)) (Set.mem_univ b) hf.contDiffOn
  have hTaylor' : Tendsto (fun x : ℝ =>
      (f x - taylorWithinEval f m Set.univ b x) / (x - b) ^ m)
      (𝓝 b) (𝓝 0) := by
    simpa only [nhdsWithin_univ] using hTaylor
  refine hTaylor'.congr' ?_
  filter_upwards with x
  rw [higherOrderTaylorPolynomial_eq m hm b x hvanish]

/-- The quotient correction in the Taylor formula, extended by its limiting
value at the expansion point. -/
noncomputable def higherOrderTaylorFactor (f : ℝ → ℝ) (m : ℕ) (b : ℝ) : ℝ → ℝ :=
  let c := iteratedDeriv m f b / (m.factorial : ℝ)
  fun x => c + (f x - (f b + c * (x - b) ^ m)) / (x - b) ^ m

/-- Taylor's Peano remainder gives a continuous factor at `b`; multiplying
this factor by `(x-b)^m` recovers `f x-f b`. -/
theorem higherOrderTaylorFactor_spec
    {f : ℝ → ℝ} (m : ℕ) (hm : 1 ≤ m) (b : ℝ)
    (hf : ContDiff ℝ m f)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < m → iteratedDeriv k f b = 0) :
    ContinuousAt (higherOrderTaylorFactor f m b) b ∧
      ∀ x, f x - f b = higherOrderTaylorFactor f m b x * (x - b) ^ m := by
  let c : ℝ := iteratedDeriv m f b / (m.factorial : ℝ)
  let R : ℝ → ℝ := fun x => (f x - (f b + c * (x - b) ^ m)) / (x - b) ^ m
  have hm0 : m ≠ 0 := by omega
  have hR : Tendsto R (𝓝 b) (𝓝 0) := by
    simpa [R, c] using higherOrderTaylor_tendsto m hm b hf hvanish
  have hq : Tendsto (higherOrderTaylorFactor f m b) (𝓝 b) (𝓝 c) := by
    simpa [higherOrderTaylorFactor, c, R] using hR.const_add c
  have hqcont : ContinuousAt (higherOrderTaylorFactor f m b) b := by
    have hqb : higherOrderTaylorFactor f m b b = c := by
      simp [higherOrderTaylorFactor, c, hm0]
    rw [ContinuousAt, hqb]
    exact hq
  refine ⟨hqcont, ?_⟩
  intro x
  by_cases hxb : x = b
  · subst x
    simp [higherOrderTaylorFactor, hm0]
  · have hpow : (x - b) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hxb)
    dsimp [higherOrderTaylorFactor, c]
    field_simp [hpow]
    ring

theorem higherOrderTaylorFactor_measurable
    {f : ℝ → ℝ} (m : ℕ) (b : ℝ) (hf : ContDiff ℝ m f) :
    Measurable (higherOrderTaylorFactor f m b) := by
  have hcont : Continuous f := by
    simpa using hf.continuous_iteratedDeriv 0 (by simp)
  have hfmeas : Measurable f := Continuous.measurable hcont
  let c : ℝ := iteratedDeriv m f b / (m.factorial : ℝ)
  let p : ℝ → ℝ := fun x => (x - b) ^ m
  have hp : Measurable p := by
    dsimp [p]
    exact (measurable_id.sub measurable_const).pow_const m
  have hn : Measurable (fun x => f x - (f b + c * p x)) := by
    exact hfmeas.sub (measurable_const.add (measurable_const.mul hp))
  change Measurable ((fun _ : ℝ => c) +
    (fun x => f x - (f b + c * (x - b) ^ m)) / fun x => (x - b) ^ m)
  simpa [p] using measurable_const.add (hn.div hp)

/-- A deterministic scalar sequence converging to a constant also converges
in measure when regarded as constant random variables. -/
private theorem deterministic_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → ℝ) (c₀ : ℝ) (hc : Tendsto c atTop (𝓝 c₀)) :
    TendstoInMeasure μ (fun n (_ω : Ω) => c n) atTop (fun _ => c₀) := by
  apply (tendstoInMeasure_iff_dist).2
  intro ε hε
  have hclose : ∀ᶠ n : ℕ in atTop, dist (c n) c₀ < ε :=
    hc (Metric.ball_mem_nhds c₀ hε)
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hclose
  refine ⟨N, ?_⟩
  intro n hn
  have hdist : dist (c n) c₀ < ε := hN n hn
  have hempty : {ω : Ω | ε ≤ dist (c n) c₀} = ∅ := by
    ext ω
    simp [not_le_of_gt hdist]
  rw [hempty, measure_empty]
  exact bot_le

/-- The source's first Slutsky step, specialized to the moving center: if
`aₙ(Xₙ-bₙ)` has a limit law, `aₙ→∞`, and `aₙ(bₙ-b)→0`, then `Xₙ→b` in
probability. The product with `1/aₙ` is the same argument as the order-one
proof. -/
theorem scaledConvergence_implies_Xn_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a bseq : ℕ → ℝ) (b : ℝ) (Xn : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (ha : Tendsto a atTop atTop)
    (hXmeas : ∀ n, Measurable (Xn n))
    (hScaledLaw : TendstoInDistribution
      (fun n ω => a n * (Xn n ω - bseq n)) atTop Z (fun _ : ℕ => μ) μ)
    (hCenter : Tendsto (fun n => a n * (bseq n - b)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (Xn n ω) b}) atTop (𝓝 0) := by
  let U₀ : ℕ → Ω → ℝ := fun n ω => a n * (Xn n ω - bseq n)
  let d : ℕ → ℝ := fun n => a n * (bseq n - b)
  let U : ℕ → Ω → ℝ := fun n ω => U₀ n ω + d n
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hCenter
  have hdInMeasure := deterministic_tendstoInMeasure μ d 0 hd
  have hUlaw : TendstoInDistribution U atTop Z (fun _ : ℕ => μ) μ := by
    have h := hScaledLaw.add_of_tendstoInMeasure_const
      (X := U₀) (Y := fun n (_ω : Ω) => d n) (Z := Z)
      hdInMeasure (fun _ => measurable_const.aemeasurable)
    apply h.congr
    · intro n
      apply ae_of_all
      intro ω
      dsimp [U, U₀, d]
    · exact ae_of_all μ fun ω => by simp
  let c : ℕ → ℝ := fun n => (a n)⁻¹
  let W : ℕ → Ω → ℝ := fun n ω => U n ω * c n
  have hc : Tendsto c atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  have hcInMeasure := deterministic_tendstoInMeasure μ c 0 hc
  have hWpair := hUlaw.continuous_comp_prodMk_of_tendstoInMeasure_const
    (X := U) (Y := fun n (_ω : Ω) => c n) (Z := Z) (c := (0 : ℝ))
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hcInMeasure
    (fun _ => measurable_const.aemeasurable)
  have hWlaw : TendstoInDistribution W atTop (fun _ : Ω => (0 : ℝ))
      (fun _ : ℕ => μ) μ := by
    simpa [W] using hWpair
  have hUmeas : ∀ n, Measurable (U n) := by
    intro n
    exact (((hXmeas n).sub measurable_const).const_mul (a n)).add_const (d n)
  have hWmeas : ∀ n, Measurable (W n) := by
    intro n
    exact (hUmeas n).mul_const (c n)
  have hWprob := distribution_to_constant_inMeasure μ W hWmeas hWlaw
  have haPositive : ∀ᶠ n : ℕ in atTop, a n ≠ 0 := by
    filter_upwards [ha.eventually_gt_atTop 1] with n hn
    exact ne_of_gt (by linarith)
  intro ε hε
  have hWε := (tendstoInMeasure_iff_dist.mp hWprob) ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp hWε δ hδ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 haPositive
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  have hEq : ∀ ω, W n ω = Xn n ω - b := by
    intro ω
    dsimp [W, U, U₀, d, c]
    field_simp [hn₂]
    ring
  have hEvents : {ω | ε ≤ dist (Xn n ω) b} = {ω | ε ≤ dist (W n ω) 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hEq ω]
    simp [Real.dist_eq]
  rw [hEvents]
  exact hn₁

/-- Higher-order delta method in the notes' Taylor proof order. The scaled
centered variables first converge after moving the deterministic center from
`bₙ` to `b`; Taylor's degree-m polynomial collapses by the vanishing
derivatives, and its Peano factor converges in probability to
`f^(m)(b)/m!`. Slutsky then gives the stated power limit. -/
theorem deltaMethod_higherOrder
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ)
    (hf : ContDiff ℝ m f)
    (a bseq : ℕ → ℝ) (b : ℝ)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < m → iteratedDeriv k f b = 0)
    (Xn : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (ha : Tendsto a atTop atTop) (hb : Tendsto bseq atTop (𝓝 b))
    (hXmeas : ∀ n, Measurable (Xn n))
    (hScaledLaw : TendstoInDistribution
      (fun n ω => a n * (Xn n ω - bseq n)) atTop Z (fun _ : ℕ => μ) μ)
    (hCenter : Tendsto (fun n => a n * (bseq n - b)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω => a n ^ m * (f (Xn n ω) - f (bseq n))) atTop
      (fun ω => (iteratedDeriv m f b / (m.factorial : ℝ)) * Z ω ^ m)
      (fun _ : ℕ => μ) μ := by
  let U₀ : ℕ → Ω → ℝ := fun n ω => a n * (Xn n ω - bseq n)
  let d : ℕ → ℝ := fun n => a n * (bseq n - b)
  let U : ℕ → Ω → ℝ := fun n ω => a n * (Xn n ω - b)
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hCenter
  have hdInMeasure := deterministic_tendstoInMeasure μ d 0 hd
  have hUlaw : TendstoInDistribution U atTop Z (fun _ : ℕ => μ) μ := by
    have h := hScaledLaw.add_of_tendstoInMeasure_const
      (X := U₀) (Y := fun n (_ω : Ω) => d n) (Z := Z)
      hdInMeasure (fun _ => measurable_const.aemeasurable)
    apply h.congr
    · intro n
      apply ae_of_all
      intro ω
      dsimp [U, U₀, d]
      ring
    · exact ae_of_all μ fun ω => by simp
  have hXprob := scaledConvergence_implies_Xn_tendstoInMeasure
    μ a bseq b Xn Z ha hXmeas hScaledLaw hCenter
  let q : ℝ → ℝ := higherOrderTaylorFactor f m b
  let c : ℝ := iteratedDeriv m f b / (m.factorial : ℝ)
  have hqSpec := higherOrderTaylorFactor_spec m hm b hf hvanish
  have hqCont : ContinuousAt q b := by simpa [q] using hqSpec.1
  have hqMeas : Measurable q := by
    simpa [q] using higherOrderTaylorFactor_measurable m b hf
  have hqToC : Tendsto q (𝓝 b) (𝓝 c) := by
    have hR := higherOrderTaylor_tendsto m hm b hf hvanish
    simpa [q, c, higherOrderTaylorFactor] using hR.const_add c
  have hqValue : q b = c := by
    exact tendsto_nhds_unique hqCont.tendsto hqToC
  let Qn : ℕ → Ω → ℝ := fun n ω => q (Xn n ω)
  have hQprobReal := continuousAt_map_tendstoInMeasure μ Xn hXmeas b q hqMeas
    hqCont hXprob
  have hQprob : TendstoInMeasure μ Qn atTop (fun _ => c) := by
    apply (tendstoInMeasure_iff_dist).2
    intro ε hε
    simpa [Qn, hqValue, Real.dist_eq] using hQprobReal ε hε
  let Um : ℕ → Ω → ℝ := fun n ω => U n ω ^ m
  have hUmLaw : TendstoInDistribution Um atTop (fun ω => Z ω ^ m)
      (fun _ : ℕ => μ) μ := by
    have h := hUlaw.continuous_comp (g := fun x : ℝ => x ^ m) (by fun_prop)
    simpa [Um, Function.comp_def] using h
  have hQmeas : ∀ n, AEMeasurable (Qn n) μ := by
    intro n
    exact ((hqMeas.comp (hXmeas n)).aemeasurable)
  have hLeadingLaw := hUmLaw.continuous_comp_prodMk_of_tendstoInMeasure_const
    (X := Um) (Y := Qn) (Z := fun ω => Z ω ^ m) (c := c)
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hQprob hQmeas
  let e : ℕ → ℝ := fun n => q (bseq n) * d n ^ m
  have hqbn : Tendsto (fun n => q (bseq n)) atTop (𝓝 c) := by
    have h := hqCont.tendsto.comp hb
    simpa [Function.comp_def, hqValue] using h
  have hdPow : Tendsto (fun n => d n ^ m) atTop (𝓝 0) := by
    have hm0 : m ≠ 0 := by omega
    simpa [hm0] using hd.pow m
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hqbn.mul hdPow
  have heInMeasure := deterministic_tendstoInMeasure μ e 0 he
  let L : Ω → ℝ := fun ω => c * Z ω ^ m
  have hFinal := hLeadingLaw.continuous_comp_prodMk_of_tendstoInMeasure_const
    (X := fun n ω => Um n ω * Qn n ω) (Y := fun n (_ω : Ω) => e n)
    (Z := fun ω => Z ω ^ m * c) (c := (0 : ℝ))
    (g := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop) heInMeasure
    (fun _ => measurable_const.aemeasurable)
  have hFinal' : TendstoInDistribution
      (fun n ω => Qn n ω * Um n ω - e n) atTop L
      (fun _ : ℕ => μ) μ := by
    apply hFinal.congr
    · intro n
      apply ae_of_all
      intro ω
      ring
    · exact ae_of_all μ fun ω => by
        dsimp [L, c]
        ring
  have hIdentity (n : ℕ) (ω : Ω) :
      a n ^ m * (f (Xn n ω) - f (bseq n)) =
        Qn n ω * Um n ω - e n := by
    have hx := hqSpec.2 (Xn n ω)
    have hb' := hqSpec.2 (bseq n)
    dsimp [q, Qn, Um, U, e, d, c]
    rw [show f (Xn n ω) - f (bseq n) =
      (f (Xn n ω) - f b) - (f (bseq n) - f b) by ring]
    rw [hx, hb']
    rw [mul_pow, mul_pow]
    ring
  apply hFinal'.congr
  · intro n
    apply ae_of_all
    intro ω
    exact (hIdentity n ω).symm
  · exact ae_of_all μ fun ω => by simp [L, c]

end ProSto.Basics
