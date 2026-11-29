import ProSto.Martingales.DoobStoppingFullSourceTheorem
import ProSto.Poisson.PpsStrongMarkovFullSourceTheorem
import ProSto.Brownian.BmreflecFullSourceTheorem

/-!
# The summary formulas printed on the title page of the course

Source: `cours-prosto.tex`, lines 190, 191, 194, 195 (the `gather*` block in
`\date{...}`). Each display is a one-line emblem of a theorem proved in a
later chapter; we state it for the actual objects of that chapter with the
chapter's own hypotheses.

* line 190: `E(M_{n+1} | F_n) = M_n` for a martingale (Mathlib's
  `Martingale` on the original filtration);
* line 191: `E(M_0) = E(M_{n ∧ T})` for a martingale and a (possibly infinite)
  stopping time, with integrability of `M_{n∧T}`;
* line 194: `E(f(N_{T+t} - N_T) | F_T) = E(f(N_t - N_0))` for the simple Poisson
  process built from iid exponential waits, its natural filtration, the literal
  source stopping σ-algebra, every bounded `f : ℕ → ℝ` and every stopping time.
  Since `N_T` is only defined on `{T < ∞}`, the general form carries the
  indicator of `{T < ∞}`; when `T < ∞` almost surely the literal display holds;
* line 195: `sup_{s∈[0,t]} B_s` has the law of `|B_t|` (standard Brownian motion,
  complete filtration convention of the Brownian chapter).
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Basics

/-- Line 190: one-step martingale identity `E(M_{n+1} | F_n) = M_n` a.s. -/
theorem source_frontmatter_martingale_one_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (n : ℕ) :
    μ[M (n + 1) | ℱ n] =ᵐ[μ] M n :=
  hM.condExp_ae_eq (Nat.le_succ n)

/-- Line 191: `E(M_0) = E(M_{n∧T})` for a martingale and any stopping time
(possibly infinite), with integrability of the stopped variable. -/
theorem source_frontmatter_martingale_stopped_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    Integrable (stoppedProcess M T n) μ ∧
    (∀ ω, stoppedProcess M T n ω = M (min (n : WithTop ℕ) (T ω)).untopA ω) ∧
    ∫ ω, M 0 ω ∂μ = ∫ ω, stoppedProcess M T n ω ∂μ := by
  obtain ⟨hi, he⟩ :=
    ((ProSto.Martingales.doobStopping_full_source_theorem μ ℱ M T hT).1 hM).2.1 n
  exact ⟨hi, fun ω => rfl, he.symm⟩

open ProSto.Poisson in
/-- Line 194, general form: for every stopping time `T` of the natural
filtration of the Poisson process and every bounded `f : ℕ → ℝ`,
`E(f(N_{T+t} - N_T) 1_{T<∞} | F_T) = E(f(N_t - N_0)) 1_{T<∞}` a.s.
Here `N = sourcePoissonIidPath E`, `N_{T+t} = sourcePoissonStoppedFuture E T · t`,
`N_T = sourcePoissonStoppedCount E T` and `F_T` is the literal source stopping
σ-algebra. -/
theorem source_frontmatter_poisson_stopped_future_indicator
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (f : ℕ → ℝ) (hf : ∃ C, ∀ k, |f k| ≤ C) (t : ℝ≥0) :
    Integrable (fun ω => f (sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω 0)) P ∧
    P[fun ω => f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω) *
        {ω | T ω < ∞}.indicator (fun _ => (1 : ℝ)) ω |
        sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P]
      fun ω => (∫ ω', f (sourcePoissonIidPath E ω' t - sourcePoissonIidPath E ω' 0) ∂P) *
        {ω | T ω < ∞}.indicator (fun _ => (1 : ℝ)) ω := by
  obtain ⟨C, hC⟩ := hf
  have hTm : Measurable T := hT.measurable'
  have hSm : MeasurableSet {ω | T ω < ∞} := measurableSet_lt hTm measurable_const
  have hFle : (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT) ≤ mΩ := sourcePoissonStoppingSigma_le _ T hT
  have hSF : MeasurableSet[(sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)] {ω | T ω < ∞} := by
    refine ⟨hSm, fun s => ?_⟩
    have he : {ω | T ω < ∞} ∩ {ω | T ω ≤ (s : ℝ≥0∞)} = {ω | T ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun h => h.trans_lt ENNReal.coe_lt_top
    rw [he]; exact hT s
  have hfm : Measurable f := measurable_of_countable f
  have hg : Measurable (fun p : ℝ≥0 → ℕ => f (p t)) := hfm.comp (measurable_pi_apply t)
  have hgb : ∀ p : ℝ≥0 → ℕ, ‖f (p t)‖ ≤ C := fun p => by
    rw [Real.norm_eq_abs]; exact hC _
  let c : ℝ := ∫ p, f (p t) ∂(sourcePoissonProcessLaw rate)
  -- the stopped-shift computation, for any stopping time
  have key : ∀ (S : Ω → ℝ≥0∞) (hS : IsStoppingTime (sourcePoissonNaturalFiltration E hE) S)
      (A : Set Ω), MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) S hS] A →
      ∫ ω in A ∩ {ω | S ω < ∞}, f (sourcePoissonStoppedShift E S ω t) ∂P =
        (P (A ∩ {ω | S ω < ∞})).toReal * c := by
    intro S hS A hA
    have hlawA := sourcePoisson_stopped_shift_restricted_law P E hE rate hr hlaw hind S hS A hA
    have hsh : Measurable (sourcePoissonStoppedShift E S) :=
      measurable_sourcePoissonStoppedShift E hE S hS.measurable'
    have hm := integral_map (μ := P.restrict (A ∩ {ω | S ω < ∞}))
      (f := fun p : ℝ≥0 → ℕ => f (p t)) hsh.aemeasurable hg.aestronglyMeasurable
    rw [hlawA, integral_smul_measure, smul_eq_mul] at hm
    exact hm.symm
  -- the constant: T = 0
  have h0 : IsStoppingTime (sourcePoissonNaturalFiltration E hE) (fun _ : Ω => (0 : ℝ≥0∞)) := by
    intro s
    exact MeasurableSet.const _
  have heq0 : ∀ ω, f (sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω 0) =
      f (sourcePoissonStoppedShift E (fun _ => (0 : ℝ≥0∞)) ω t) := by
    intro ω
    simp [sourcePoissonStoppedShift, sourcePoissonStoppedFuture, sourcePoissonStoppedCount]
  have hc : ∫ ω', f (sourcePoissonIidPath E ω' t - sourcePoissonIidPath E ω' 0) ∂P = c := by
    have h := key _ h0 univ MeasurableSet.univ
    have hset : (univ ∩ {ω : Ω | (0 : ℝ≥0∞) < ∞}) = univ := by ext; simp
    rw [hset, Measure.restrict_univ, measure_univ, ENNReal.toReal_one, one_mul] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall heq0)
  have hshm : ∀ (S : Ω → ℝ≥0∞), Measurable S →
      Measurable (fun ω => f (sourcePoissonStoppedShift E S ω t)) := fun S hS =>
    hg.comp (measurable_sourcePoissonStoppedShift E hE S hS)
  have hint0 : Integrable (fun ω => f (sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω 0)) P := by
    have hm : Measurable (fun ω => f (sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω 0)) := by
      simpa only [heq0] using hshm _ measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  refine ⟨hint0, ?_⟩
  rw [hc]
  let ind : Ω → ℝ := {ω | T ω < ∞}.indicator (fun _ => (1 : ℝ))
  let L : Ω → ℝ := fun ω =>
    f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω) * ind ω
  have hLeq : L = {ω | T ω < ∞}.indicator (fun ω => f (sourcePoissonStoppedShift E T ω t)) := by
    funext ω
    by_cases h : T ω < ∞
    · simp [L, ind, h, sourcePoissonStoppedShift]
    · simp [L, ind, h]
  have hLint : Integrable L P := by
    rw [hLeq]
    refine (Integrable.of_bound (hshm T hTm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)).indicator hSm
  have hindF : StronglyMeasurable[(sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)] ind :=
    (stronglyMeasurable_const.indicator hSF)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hFle hLint (fun s _ _ => ?_)
    (fun A hA _ => ?_) (hindF.const_mul c).aestronglyMeasurable).symm
  · exact (Integrable.of_bound ((hindF.const_mul c).mono hFle).aestronglyMeasurable |c|
      (Filter.Eventually.of_forall fun ω => by
        by_cases h : T ω < ∞ <;> simp [ind, h])).integrableOn
  · have hA' : MeasurableSet A := hFle _ hA
    change ∫ ω in A, c * ind ω ∂P = ∫ ω in A, L ω ∂P
    rw [hLeq, setIntegral_indicator hSm, key T hT A hA, integral_const_mul]
    have : ∫ ω in A, ind ω ∂P = (P (A ∩ {ω | T ω < ∞})).toReal := by
      simp only [ind]
      rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply hSm, inter_comm]
    rw [this, mul_comm]

open ProSto.Poisson in
/-- Line 194, literal form: when the stopping time is almost surely finite,
`E(f(N_{T+t} - N_T) | F_T) = E(f(N_t - N_0))` almost surely, for every bounded
`f : ℕ → ℝ`. -/
theorem source_frontmatter_poisson_stopped_future
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (hfin : ∀ᵐ ω ∂P, T ω < ∞)
    (f : ℕ → ℝ) (hf : ∃ C, ∀ k, |f k| ≤ C) (t : ℝ≥0) :
    Integrable (fun ω => f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω)) P ∧
    Integrable (fun ω => f (sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω 0)) P ∧
    P[fun ω => f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω) |
        sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] =ᵐ[P]
      fun _ => ∫ ω', f (sourcePoissonIidPath E ω' t - sourcePoissonIidPath E ω' 0) ∂P := by
  obtain ⟨h1, h2⟩ :=
    source_frontmatter_poisson_stopped_future_indicator P E hE rate hr hlaw hind T hT f hf t
  have hindae : ∀ᵐ ω ∂P, {ω | T ω < ∞}.indicator (fun _ => (1 : ℝ)) ω = 1 := by
    filter_upwards [hfin] with ω hω
    simp [hω]
  have hcongr : (fun ω => f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω) *
        {ω | T ω < ∞}.indicator (fun _ => (1 : ℝ)) ω) =ᵐ[P]
      fun ω => f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω) := by
    filter_upwards [hindae] with ω hω
    rw [hω, mul_one]
  obtain ⟨C, hC⟩ := hf
  have hTm : Measurable T := hT.measurable'
  have hm : Measurable (fun ω =>
      f (sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω)) :=
    (measurable_of_countable f).comp ((measurable_pi_apply t).comp
      (measurable_sourcePoissonStoppedShift E hE T hTm))
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _), h1, ?_⟩
  refine (condExp_congr_ae hcongr.symm).trans (h2.trans ?_)
  filter_upwards [hindae] with ω hω
  rw [hω, mul_one]

/-- Line 195: for a standard real Brownian motion (complete filtration
convention of the Brownian chapter) and every `t ≥ 0`, the running supremum
`sup_{s∈[0,t]} B_s` is measurable and has the law of `|B_t|`. -/
theorem source_frontmatter_brownian_supremum_abs_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : ProSto.Brownian.BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) :
    Measurable (ProSto.Brownian.pathSupremum (B := B) t) ∧
    P.map (ProSto.Brownian.pathSupremum (B := B) t) = P.map (fun ω => |B t ω|) := by
  have h := ProSto.Brownian.bmreflec_full_source_theorem P F hcomplete B hB hm t
  exact ⟨h.1, h.2.2⟩

end ProSto.Basics
