import ProSto.Martingales.MartingaleCltConditionalTails
import ProSto.Basics.TightnessValleePoussin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Partiel 2026–2027, exercise « TLC martingale avec variance limite aléatoire » (part a)

Source: `partiel-prosto-2026-2027.tex`, statement lines 282–356, solution lines 732–823
(questions 1–4 of the solution). This module contains the **shared setting** of the whole
exercise (definitions of `Δ_k`, `v_k`, `⟨M⟩_n`, `V_n`, `L_n(ε)`, `φ_{n,k}(t)`, `ρ_{n,k}(t)`,
`R_n(t)`, `P_{n,j}(t)`, `q(t)` and the structure `Setting` of the standing hypotheses), so that
it can be imported by the modules treating the remaining questions.

Conventions.
* `(Ω, P)` probability space, `ℱ : Filtration ℕ mΩ`, `M : ℕ → Ω → ℝ`.
* `a : ℕ → ℝ` with `0 < a n` for `n ≥ 1` (the source indexes `(a_n)_{n≥1}`; `a 0` is unused
  junk and no hypothesis is put on it).
* `Δ_k = M_k - M_{k-1}` is `incr M k` (only used for `k ≥ 1`), `v_k = E(Δ_k² | ℱ_{k-1})` is
  `condVar P ℱ M k` (Mathlib's conditional expectation `P[· | ℱ (k-1)]`, i.e. a fixed
  `ℱ_{k-1}`-strongly measurable version), `⟨M⟩_n = Σ_{k=1}^n v_k` is `bracket P ℱ M n`
  (sum over `Finset.Icc 1 n`).
* `E(Δ_k² 1_{|Δ_k|>δ} | ℱ_{k-1})` uses the existing project function
  `ProSto.Martingales.martingaleCltTailSquare δ x = if δ < |x| then x² else 0`.
* Convergence in probability is Mathlib's `TendstoInMeasure P · atTop ·`.
* Complex exponentials `e^{ix}` are `Complex.exp (x * I)`.
-/

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal Topology NNReal

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Exams.P2627Ex5

open ProSto.Martingales

/-! ## Elementary Taylor estimates (question 2, solution lines 759–765) -/

theorem norm_cexp_sub_one_le (s : ℝ) : ‖cexp (s * I) - 1‖ ≤ |s| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)
  rw [mul_comm] at this
  simpa [Real.norm_eq_abs] using this

theorem hasDerivAt_ofReal_mul_I (s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
  simpa using (hasDerivAt_id s).ofReal_comp.mul_const I

theorem hasDerivAt_cexp_mul_I (s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (s * I)) (I * cexp (s * I)) s := by
  have h := (hasDerivAt_ofReal_mul_I s).cexp
  simpa [mul_comm] using h

theorem hasDerivAt_ofReal_sq_div (s : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 / 2) (s : ℂ) s := by
  have h := ((hasDerivAt_pow 2 (s : ℂ)).div_const 2).comp_ofReal
  convert h using 1
  norm_num

theorem taylor1_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖cexp (x * I) - 1 - x * I‖ ≤ x ^ 2 / 2 := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun s : ℝ => cexp (s * I) - 1 - s * I) (f' := fun s => I * (cexp (s * I) - 1))
    (B := fun s => s ^ 2 / 2) (B' := fun s => s) (by fun_prop) ?_ (by simp) ?_ ?_
  · exact key ⟨hx, le_rfl⟩
  · intro s _
    have h := ((hasDerivAt_cexp_mul_I s).sub_const 1).sub (hasDerivAt_ofReal_mul_I s)
    convert h.hasDerivWithinAt using 1
    ring
  · intro s
    convert (hasDerivAt_pow 2 s).div_const 2 using 1
    norm_num
  · intro s hs
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_cexp_sub_one_le s).trans (le_of_eq (abs_of_nonneg hs.1))

theorem taylor2_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 / 6 := by
  have hcont : Continuous (fun s : ℝ => cexp (s * I) - 1 - s * I + (s : ℂ) ^ 2 / 2) := by
    fun_prop
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun s : ℝ => cexp (s * I) - 1 - s * I + (s : ℂ) ^ 2 / 2)
    (f' := fun s => I * (cexp (s * I) - 1 - s * I))
    (B := fun s => s ^ 3 / 6) (B' := fun s => s ^ 2 / 2) hcont.continuousOn ?_ (by simp) ?_ ?_
  · rw [abs_of_nonneg hx]; exact key ⟨hx, le_rfl⟩
  · intro s _
    have h := (((hasDerivAt_cexp_mul_I s).sub_const 1).sub
      (hasDerivAt_ofReal_mul_I s)).add (hasDerivAt_ofReal_sq_div s)
    convert h.hasDerivWithinAt using 1
    ring_nf; simp [Complex.I_sq]
  · intro s
    convert (hasDerivAt_pow 3 s).div_const 6 using 1
    norm_num; ring
  · intro s hs
    rw [norm_mul, Complex.norm_I, one_mul]
    exact taylor1_nonneg hs.1

theorem taylor2_conj (x : ℝ) :
    ‖cexp ((-x : ℝ) * I) - 1 - ((-x : ℝ) : ℂ) * I + (((-x : ℝ) : ℂ)) ^ 2 / 2‖ =
      ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ := by
  rw [← Complex.norm_conj (cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2)]
  congr 1
  simp [map_sub, map_add, ← Complex.exp_conj, map_div₀, map_ofNat]

/-- Solution lines 759–762: `|e^{ix} - 1 - ix + x²/2| ≤ |x|³/6`. The source states it for
`|x| ≤ 1` (Taylor formula with integral remainder); it is in fact valid for every real `x`,
which is what is proved here (the case `|x| ≤ 1` is `sol_q2_taylor_small`). -/
theorem taylor2_le (x : ℝ) :
    ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · exact taylor2_nonneg hx
  · have h := taylor2_nonneg (x := -x) (by linarith)
    rw [taylor2_conj, abs_neg] at h
    exact h

/-- Solution lines 759–762, exactly as printed (for `|x| ≤ 1`). -/
theorem sol_q2_taylor_small (x : ℝ) (_hx : |x| ≤ 1) :
    ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 / 6 :=
  taylor2_le x

/-- The "on admet" inequality of question 2 (statement lines 306–308), as a predicate on the
constant `C`: `|e^{ix} - 1 - ix + x²/2| ≤ C x² min{|x|,1}` for every real `x`. It is used as a
hypothesis of the dependent claims (it is admitted in the statement); it is also proved below
with `C = 1` (`taylorRemainderHyp_one`). -/
def TaylorRemainderHyp (C : ℝ) : Prop :=
  ∀ x : ℝ, ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ C * x ^ 2 * min |x| 1

/-- Solution lines 764–765: for `|x| > 1` a direct bound of the form `C x²` (here `C = 1`). -/
theorem sol_q2_taylor_large (x : ℝ) (_hx : 1 < |x|) :
    ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ 1 * x ^ 2 := by
  have h1 : ‖cexp (x * I) - 1 - x * I‖ ≤ |x| ^ 2 / 2 := by
    rcases le_total 0 x with hx | hx
    · rw [sq_abs]; exact taylor1_nonneg hx
    · have h := taylor1_nonneg (x := -x) (by linarith)
      rw [← Complex.norm_conj (cexp (x * I) - 1 - x * I)]
      have he : (starRingEnd ℂ) (cexp (x * I) - 1 - x * I) =
          cexp ((-x : ℝ) * I) - 1 - ((-x : ℝ) : ℂ) * I := by
        simp [map_sub, ← Complex.exp_conj]
      rw [he, sq_abs]
      simpa using h
  have h2 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
  calc ‖cexp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖
      ≤ ‖cexp (x * I) - 1 - x * I‖ + ‖(x : ℂ) ^ 2 / 2‖ := norm_add_le _ _
    _ ≤ x ^ 2 / 2 + x ^ 2 / 2 := by rw [h2, ← sq_abs x]; linarith
    _ = 1 * x ^ 2 := by ring

/-- Solution lines 764–765: "les deux estimations fournissent l'inégalité annoncée", here with
`C = 1`. -/
theorem taylorRemainderHyp_one : TaylorRemainderHyp 1 := by
  intro x
  rcases le_or_gt |x| 1 with hx | hx
  · rw [min_eq_left hx]
    refine (sol_q2_taylor_small x hx).trans ?_
    have : |x| ^ 3 = x ^ 2 * |x| := by rw [← sq_abs x]; ring
    rw [this]
    nlinarith [sq_nonneg x, abs_nonneg x, mul_nonneg (sq_nonneg x) (abs_nonneg x)]
  · rw [min_eq_right hx.le, mul_one]
    exact sol_q2_taylor_large x hx

/-- The admitted inequality holds for some constant (statement lines 306–308). -/
theorem taylorRemainderHyp_exists : ∃ C : ℝ, TaylorRemainderHyp C := ⟨1, taylorRemainderHyp_one⟩

theorem TaylorRemainderHyp.nonneg {C : ℝ} (hC : TaylorRemainderHyp C) : 0 ≤ C := by
  have h := hC 1
  simp only [abs_one, min_self, one_pow, mul_one] at h
  exact (norm_nonneg _).trans h

/-- Solution line 803: for `a ≥ 0`, `0 ≤ e^{-a} - 1 + a ≤ a²/2`. -/
theorem sol_q4_exp_bound {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  have hlow : ∀ s : ℝ, 0 ≤ Real.exp (-s) - 1 + s := fun s => by
    linarith [Real.one_sub_le_exp_neg s]
  refine ⟨hlow u, ?_⟩
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
    (f := fun s : ℝ => Real.exp (-s) - 1 + s) (f' := fun s => 1 - Real.exp (-s))
    (B := fun s => s ^ 2 / 2) (B' := fun s => s) (by fun_prop) ?_ (by simp) ?_ ?_
  · have := key ⟨hu, le_rfl⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (hlow u)] at this
  · intro s _
    have h := (((hasDerivAt_id' s).neg.exp).sub_const 1).add (hasDerivAt_id' s)
    convert h.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]; ring
  · intro s
    convert (hasDerivAt_pow 2 s).div_const 2 using 1
    norm_num
  · intro s hs
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [Real.one_sub_le_exp_neg s]

/-- `|e^{-u} - e^{-w}| ≤ |u - w|` for `u, w ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |Real.exp (-u) - Real.exp (-w)| ≤ |u - w| := by
  wlog huw : u ≤ w generalizing u w
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hw hu (le_of_not_ge huw)
  have h1 : Real.exp (-w) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-w) = Real.exp (-u) * Real.exp (-(w - u)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 := Real.one_sub_le_exp_neg (w - u)
  rw [h2]
  nlinarith [Real.exp_pos (-u)]

/-- Telescoping bound `|∏ z_k - ∏ w_k| ≤ Σ |z_k - w_k|` when all `|z_k|, |w_k| ≤ 1`. -/
theorem norm_prod_sub_prod_le (s : Finset ℕ) (z w : ℕ → ℂ) (hz : ∀ k ∈ s, ‖z k‖ ≤ 1)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ 1) :
    ‖∏ k ∈ s, z k - ∏ k ∈ s, w k‖ ≤ ∑ k ∈ s, ‖z k - w k‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hz' : ∀ k ∈ s, ‖z k‖ ≤ 1 := fun k hk => hz k (Finset.mem_insert_of_mem hk)
    have hw' : ∀ k ∈ s, ‖w k‖ ≤ 1 := fun k hk => hw k (Finset.mem_insert_of_mem hk)
    have hzj := hz j (Finset.mem_insert_self j s)
    have hpw : ‖∏ k ∈ s, w k‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hw'
    have e : z j * ∏ k ∈ s, z k - w j * ∏ k ∈ s, w k =
        z j * (∏ k ∈ s, z k - ∏ k ∈ s, w k) + (z j - w j) * ∏ k ∈ s, w k := by ring
    rw [e]
    calc _ ≤ ‖z j * (∏ k ∈ s, z k - ∏ k ∈ s, w k)‖ + ‖(z j - w j) * ∏ k ∈ s, w k‖ :=
          norm_add_le _ _
      _ ≤ 1 * (∑ k ∈ s, ‖z k - w k‖) + ‖z j - w j‖ * 1 := by
          rw [norm_mul, norm_mul]
          gcongr
          exact ih hz' hw'
      _ = _ := by ring

/-! ## Convergence in probability: a small toolkit -/

section Toolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem measureReal_mono_ae' {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem tim_zero_iff {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → Ω → E) :
    TendstoInMeasure P f atTop 0 ↔
      ∀ ε, 0 < ε → Tendsto (fun n => P.real {ω | ε ≤ ‖f n ω‖}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp

theorem tim_of_norm_le {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → Ω → E)
    (g : ℕ → Ω → ℝ) (hfg : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ g n ω)
    (hg : TendstoInMeasure P g atTop 0) : TendstoInMeasure P f atTop 0 := by
  rw [tim_zero_iff] at hg ⊢
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ (hg ε hε)
  filter_upwards [hfg] with n hn
  apply measureReal_mono_ae'
  filter_upwards [hn] with ω hω hmem
  simp only [Real.norm_eq_abs] at hmem ⊢
  exact hmem.trans (hω.trans (le_abs_self _))

theorem tim_add {E : Type*} [SeminormedAddCommGroup E] (f g : ℕ → Ω → E)
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop 0 := by
  rw [tim_zero_iff] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (by linarith)).add (hg (ε / 2) (by linarith))
  rw [add_zero] at h
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := norm_add_le (f n ω) (g n ω)
  linarith [hcon.1, hcon.2]

theorem tim_const_mul (c : ℝ) (f : ℕ → Ω → ℝ) (hf : TendstoInMeasure P f atTop 0) :
    TendstoInMeasure P (fun n ω => c * f n ω) atTop 0 := by
  rw [tim_zero_iff] at hf ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) (hf (ε / (|c| + 1))
    (by positivity))
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul] at hω ⊢
  rw [div_le_iff₀ hc]
  nlinarith [abs_nonneg (f n ω), abs_nonneg c]

/-- Elementary tightness of a sequence of real random variables ("suite tendue"): for every
`η > 0` there is `A` with `P(|Y_n| > A) ≤ η` for **every** `n`. -/
def TightSeq (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, ∀ n, P.real {ω | A < |Y n ω|} ≤ η

theorem exists_measureReal_abs_gt_le (f : Ω → ℝ) (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, P.real {ω | A < |f ω|} ≤ η := by
  let s : ℕ → Set Ω := fun m => {ω | (m : ℝ) < |f ω|}
  have hs : ∀ m, NullMeasurableSet (s m) P := fun m =>
    (measurableSet_lt measurable_const hf.abs).nullMeasurableSet
  have hanti : Antitone s := by
    intro i j hij ω hω
    simp only [s, Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hij) hω
  have hempty : (⋂ m, s m) = ∅ := by
    ext ω
    simp only [s, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨m, hm⟩ := exists_nat_ge (|f ω|)
    exact ⟨m, hm⟩
  have ht := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  have ht' : Tendsto (fun m => P.real (s m)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa [Function.comp_def, measureReal_def] using this
  obtain ⟨m, hm⟩ := (ht'.eventually (ge_mem_nhds hη)).exists
  exact ⟨m, hm⟩

/-- Solution lines 735–736: convergence in probability to a (finite, real-valued) random
variable implies tightness. -/
theorem tight_of_tendstoInMeasure (Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (hZ : Measurable Z) (h : TendstoInMeasure P Y atTop Z) : TightSeq P Y := by
  intro η hη
  rw [tendstoInMeasure_iff_measureReal_dist] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h 1 one_pos).eventually (ge_mem_nhds (half_pos hη)))
  obtain ⟨A0, hA0⟩ := exists_measureReal_abs_gt_le (P := P) Z hZ (half_pos hη)
  choose A' hA' using fun n => exists_measureReal_abs_gt_le (P := P) (Y n) (hY n) hη
  refine ⟨|A0| + 1 + ∑ n ∈ Finset.range N, |A' n|, fun n => ?_⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |A' n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge n N with hn | hn
  · refine (measureReal_mono fun ω hω => ?_).trans (hA' n)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : |A' n| ≤ ∑ n ∈ Finset.range N, |A' n| :=
      Finset.single_le_sum (f := fun n => |A' n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hn)
    linarith [le_abs_self (A' n), abs_nonneg A0]
  · refine (measureReal_mono (s₂ := {ω | A0 < |Z ω|} ∪ {ω | 1 ≤ dist (Y n ω) (Z ω)})
      fun ω hω => ?_).trans ((measureReal_union_le _ _).trans ?_)
    · simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      push Not at hcon
      rw [Real.dist_eq] at hcon
      have := abs_sub_abs_le_abs_sub (Y n ω) (Z ω)
      linarith [le_abs_self A0]
    · linarith [hN n hn]

end Toolkit

/-! ## The setting (statement lines 284–298) -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `Δ_k = M_k - M_{k-1}` (line 288; only used for `k ≥ 1`). -/
def incr (M : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ := fun ω => M k ω - M (k - 1) ω

/-- `v_k = E(Δ_k² | ℱ_{k-1})` (line 288). -/
def condVar (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  P[fun ω => (incr M k ω) ^ 2 | ℱ (k - 1)]

/-- `⟨M⟩_n = Σ_{k=1}^n v_k` (line 288). -/
def bracket (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ k ∈ Finset.Icc 1 n, condVar P ℱ M k ω

/-- `V_n = ⟨M⟩_n / a_n²` (line 291). -/
def normBracket (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (n : ℕ) : Ω → ℝ :=
  fun ω => bracket P ℱ M n ω / (a n) ^ 2

/-- `E(Δ_k² 1_{|Δ_k| > δ} | ℱ_{k-1})`. -/
def condTail (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (δ : ℝ) (k : ℕ) :
    Ω → ℝ :=
  P[fun ω => martingaleCltTailSquare δ (incr M k ω) | ℱ (k - 1)]

/-- `L_n(ε) = a_n^{-2} Σ_{k=1}^n E(Δ_k² 1_{|Δ_k| > ε a_n} | ℱ_{k-1})` (lines 294–297). -/
def lindeberg (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (ε : ℝ)
    (n : ℕ) : Ω → ℝ :=
  fun ω => (1 / (a n) ^ 2) * ∑ k ∈ Finset.Icc 1 n, condTail P ℱ M (ε * a n) k ω

/-- The standing hypotheses of the exercise (lines 284–298):
`M` square-integrable real martingale with `M_0 = 0` (a.s.), `(a_n)_{n≥1}` deterministic,
`> 0`, `→ +∞`; (i) `V_n → V` in probability, `V` nonnegative (a.s.), finite (real-valued) and
`ℱ_0`-measurable; (ii) the conditional Lindeberg condition. -/
structure Setting (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (V : Ω → ℝ) : Prop where
  martingale : Martingale M ℱ P
  memLp_two : ∀ n, MemLp (M n) 2 P
  start : M 0 =ᵐ[P] 0
  a_pos : ∀ n, 1 ≤ n → 0 < a n
  a_tendsto : Tendsto a atTop atTop
  V_nonneg : 0 ≤ᵐ[P] V
  V_measurable : Measurable[ℱ 0] V
  hV : TendstoInMeasure P (normBracket P ℱ M a) atTop V
  hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P (lindeberg P ℱ M a ε) atTop 0

/-- Non-vacuity of the standing hypotheses: they hold for the zero martingale with `a_n = n`
and `V = 0` (on any filtered probability space). -/
theorem setting_zero_example (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) :
    Setting P ℱ (fun _ _ => 0) (fun n => (n : ℝ)) (fun _ => 0) := by
  have hz : ∀ (f : ℕ → Ω → ℝ), (∀ n, f n = fun _ => 0) → TendstoInMeasure P f atTop 0 := by
    intro f hf
    rw [tim_zero_iff]
    intro ε hε
    have : ∀ n, {ω | ε ≤ ‖f n ω‖} = ∅ := fun n => by
      ext ω; simp [hf n, not_le.mpr hε]
    simp only [this, measureReal_empty]
    exact tendsto_const_nhds
  refine ⟨martingale_zero (E := ℝ) ℱ P, fun n => MemLp.zero, ae_of_all _ fun _ => rfl,
    fun n hn => by exact_mod_cast hn, tendsto_natCast_atTop_atTop, ae_of_all _ fun _ => le_rfl,
    measurable_const, ?_, fun ε _ => ?_⟩
  · refine hz _ fun n => ?_
    funext ω
    simp [normBracket, bracket, condVar, incr]
  · refine hz _ fun n => ?_
    funext ω
    simp [lindeberg, condTail, incr, martingaleCltTailSquare]

/-! ## Basic facts -/

section Basic

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

theorem Setting.memLp_incr (h : Setting P ℱ M a V) (k : ℕ) : MemLp (incr M k) 2 P :=
  (h.memLp_two k).sub (h.memLp_two (k - 1))

theorem Setting.measurable_incr (h : Setting P ℱ M a V) (k : ℕ) : Measurable (incr M k) :=
  ((h.martingale.1 k).mono (ℱ.le k)).measurable.sub
    ((h.martingale.1 (k - 1)).mono (ℱ.le (k - 1))).measurable

theorem Setting.integrable_incr_sq (h : Setting P ℱ M a V) (k : ℕ) :
    Integrable (fun ω => (incr M k ω) ^ 2) P :=
  (h.memLp_incr k).integrable_sq

theorem Setting.integrable_incr (h : Setting P ℱ M a V) (k : ℕ) : Integrable (incr M k) P :=
  (h.memLp_incr k).integrable (by norm_num)

theorem measurable_condVar (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable (condVar P ℱ M k) :=
  (stronglyMeasurable_condExp.mono (ℱ.le (k - 1))).measurable

theorem stronglyMeasurable_condVar (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (k : ℕ) : StronglyMeasurable[ℱ (k - 1)] (condVar P ℱ M k) :=
  stronglyMeasurable_condExp

theorem measurable_normBracket (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) (n : ℕ) : Measurable (normBracket P ℱ M a n) := by
  unfold normBracket bracket
  exact (Finset.measurable_sum _ fun k _ => measurable_condVar P ℱ M k).div_const _

theorem condVar_nonneg (k : ℕ) : 0 ≤ᵐ[P] condVar P ℱ M k :=
  condExp_nonneg (.of_forall fun ω => sq_nonneg (incr M k ω))

theorem condTail_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ᵐ[P] condTail P ℱ M δ k :=
  condExp_nonneg (.of_forall fun ω => martingaleCltTailSquare_nonneg δ (incr M k ω))

theorem ae_condVar_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ condVar P ℱ M k ω :=
  ae_all_iff.mpr fun k => condVar_nonneg k

theorem normBracket_nonneg_ae : ∀ᵐ ω ∂P, ∀ n, 0 ≤ normBracket P ℱ M a n ω := by
  filter_upwards [ae_condVar_nonneg (P := P) (ℱ := ℱ) (M := M)] with ω hω n
  exact div_nonneg (Finset.sum_nonneg fun k _ => hω k) (sq_nonneg _)

theorem lindeberg_nonneg_ae (ε : ℝ) : ∀ᵐ ω ∂P, ∀ n, 0 ≤ lindeberg P ℱ M a ε n ω := by
  have h : ∀ᵐ ω ∂P, ∀ δ : ℚ, ∀ k : ℕ, True := .of_forall fun _ _ _ => trivial
  have h2 : ∀ᵐ ω ∂P, ∀ n k : ℕ, 0 ≤ condTail P ℱ M (ε * a n) k ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => condTail_nonneg (ε * a n) k
  filter_upwards [h2] with ω hω n
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hω n k)

/-- `v_k ≤ δ² + E(Δ_k² 1_{|Δ_k|>δ} | ℱ_{k-1})` a.s. -/
theorem Setting.condVar_le_small_tail (h : Setting P ℱ M a V) (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    ∀ᵐ ω ∂P, condVar P ℱ M k ω ≤ δ ^ 2 + condTail P ℱ M δ k ω := by
  have ht := martingaleCltTailSquare_integrable P (incr M k) (h.measurable_incr k)
    (h.memLp_incr k) δ
  have hle := condExp_mono (m := ℱ (k - 1)) (h.integrable_incr_sq k)
    ((integrable_const (δ ^ 2)).add ht)
    (.of_forall fun ω => martingaleClt_square_le_small_tail δ (incr M k ω) hδ)
  have ha := condExp_add (integrable_const (δ ^ 2)) ht (ℱ (k - 1))
  have hc := condExp_const (μ := P) (ℱ.le (k - 1)) (δ ^ 2)
  filter_upwards [hle, ha] with ω hω haω
  change P[(fun ω => (incr M k ω) ^ 2) | ℱ (k - 1)] ω ≤ _
  change P[(fun _ : Ω => δ ^ 2) + (fun ω => martingaleCltTailSquare δ (incr M k ω)) |
    ℱ (k - 1)] ω = _ at haω
  rw [haω] at hω
  simpa only [Pi.add_apply, hc, condTail] using hω

/-- `E(Δ_k | ℱ_{k-1}) = 0` a.s. -/
theorem Setting.condExp_incr (h : Setting P ℱ M a V) (k : ℕ) :
    P[incr M k | ℱ (k - 1)] =ᵐ[P] 0 := by
  have h1 := h.martingale.condExp_ae_eq (Nat.sub_le k 1)
  have h2 : P[M (k - 1) | ℱ (k - 1)] = M (k - 1) :=
    condExp_of_stronglyMeasurable (ℱ.le _) (h.martingale.1 (k - 1))
      (h.martingale.integrable (k - 1))
  have h3 := condExp_sub (h.martingale.integrable k) (h.martingale.integrable (k - 1))
    (ℱ (k - 1))
  filter_upwards [h1, h3] with ω h1ω h3ω
  change P[M k - M (k - 1) | ℱ (k - 1)] ω = 0
  rw [h3ω, Pi.sub_apply, h1ω, h2, sub_self]

end Basic

/-! ## Further objects of questions 1–4 -/

/-- `max_{1≤k≤n} v_k / a_n²` (line 304); `0` for `n = 0` (empty range, never used). -/
def maxNormVar (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Ω → ℝ := fun ω =>
  if hn : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).sup' hn (fun k => condVar P ℱ M k ω / (a n) ^ 2) else 0

/-- `e^{i t Δ_k / a_n}`. -/
def charIncr (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ) (n k : ℕ) : Ω → ℂ :=
  fun ω => cexp ((t * incr M k ω / a n : ℝ) * I)

/-- `φ_{n,k}(t) = E(e^{i t Δ_k / a_n} | ℱ_{k-1})` (line 318). -/
def phi (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ)
    (n k : ℕ) : Ω → ℂ :=
  P[charIncr M a t n k | ℱ (k - 1)]

/-- `ρ_{n,k}(t) = E(e^{i t Δ_k / a_n} | ℱ_{k-1}) - 1 + t² v_k / (2 a_n²)` (lines 310–311). -/
def rho (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ)
    (n k : ℕ) : Ω → ℂ :=
  fun ω => phi P ℱ M a t n k ω - 1 + ((t ^ 2 * condVar P ℱ M k ω / (2 * (a n) ^ 2) : ℝ) : ℂ)

/-- `R_n(t) = Σ_{k=1}^n |ρ_{n,k}(t)|` (line 313). -/
def remR (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ)
    (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ k ∈ Finset.Icc 1 n, ‖rho P ℱ M a t n k ω‖

/-- `a_n^{-4} Σ_{k=1}^n v_k²` (line 316). -/
def sumSq (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Ω → ℝ :=
  fun ω => (1 / (a n) ^ 4) * ∑ k ∈ Finset.Icc 1 n, (condVar P ℱ M k ω) ^ 2

/-- `P_{n,j}(t) = Π_{k=1}^j φ_{n,k}(t)`, `P_{n,0}(t) = 1` (empty product) (line 319). -/
def prodPhi (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ)
    (n j : ℕ) : Ω → ℂ :=
  fun ω => ∏ k ∈ Finset.Icc 1 j, phi P ℱ M a t n k ω

/-- `q(t) = exp(-t² V / 2)` (line 322). -/
def qlim (V : Ω → ℝ) (t : ℝ) : Ω → ℝ := fun ω => Real.exp (-(t ^ 2 / 2 * V ω))

/-- `b_{n,k} = t² v_k / (2 a_n²)` (solution line 799). -/
def bnk (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℕ → ℝ) (t : ℝ)
    (n k : ℕ) : Ω → ℝ :=
  fun ω => t ^ 2 * condVar P ℱ M k ω / (2 * (a n) ^ 2)

section Questions

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

theorem tim_norm {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → Ω → E)
    (hf : TendstoInMeasure P f atTop 0) :
    TendstoInMeasure P (fun n ω => ‖f n ω‖) atTop 0 := by
  rw [tim_zero_iff] at hf ⊢
  simpa using hf

theorem tim_sub_iff {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E) :
    TendstoInMeasure P f atTop g ↔ TendstoInMeasure P (fun n ω => f n ω - g ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm, tendstoInMeasure_iff_norm]
  simp

/-! ### Question 1 -/

/-- **Question 1, first part** (line 303): `(V_n)_{n}` is tight. -/
theorem q1_tight (h : Setting P ℱ M a V) : TightSeq P (normBracket P ℱ M a) :=
  tight_of_tendstoInMeasure _ V (measurable_normBracket P ℱ M a)
    (h.V_measurable.mono (ℱ.le 0) le_rfl) h.hV

/-- Question 1, first part, in the compact-set form of tightness of the laws
(project definition `ProSto.Basics.IsTightFamily`). -/
theorem q1_tight_laws (h : Setting P ℱ M a V) :
    ProSto.Basics.IsTightFamily (fun n => P.map (normBracket P ℱ M a n)) := by
  intro ε hε0 hεtop
  obtain ⟨A, hA⟩ := q1_tight h ε.toReal (ENNReal.toReal_pos hε0 hεtop)
  refine ⟨Metric.closedBall 0 |A|, isCompact_closedBall _ _, fun n => ?_⟩
  rw [Measure.map_apply (measurable_normBracket P ℱ M a n)
    Metric.isClosed_closedBall.measurableSet.compl]
  have hsub : normBracket P ℱ M a n ⁻¹' (Metric.closedBall 0 |A|)ᶜ ⊆
      {ω | A < |normBracket P ℱ M a n ω|} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq,
      sub_zero, not_le] at hω
    exact lt_of_le_of_lt (le_abs_self A) hω
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_toReal hεtop]
  exact ENNReal.ofReal_le_ofReal (hA n)

/-- Solution lines 737–743: for every `ε > 0`,
`v_k / a_n² ≤ ε² + E(Δ_k²/a_n² 1_{|Δ_k| > ε a_n} | ℱ_{k-1})` a.s. -/
theorem sol_q1_condVar_le (h : Setting P ℱ M a V) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    ∀ᵐ ω ∂P, condVar P ℱ M k ω / (a n) ^ 2 ≤ ε ^ 2 +
      P[fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω) / (a n) ^ 2 | ℱ (k - 1)] ω := by
  have ha := h.a_pos n hn
  have h1 := h.condVar_le_small_tail (ε * a n) (by positivity) k
  have e : (fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω) / (a n) ^ 2) =
      ((a n) ^ 2)⁻¹ • (fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω)) := by
    funext ω; simp [smul_eq_mul, div_eq_inv_mul]
  have h2 := condExp_smul (𝕜 := ℝ) ((a n) ^ 2)⁻¹
    (fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω)) (ℱ (k - 1)) (μ := P)
  rw [e]
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [h2ω]
  change condVar P ℱ M k ω / (a n) ^ 2 ≤ ε ^ 2 + ((a n) ^ 2)⁻¹ * condTail P ℱ M (ε * a n) k ω
  have hpos : 0 < (a n) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have : (ε ^ 2 + ((a n) ^ 2)⁻¹ * condTail P ℱ M (ε * a n) k ω) * (a n) ^ 2 =
      (ε * a n) ^ 2 + condTail P ℱ M (ε * a n) k ω := by
    field_simp
  rw [this]; exact h1ω

/-- Solution lines 745–748: `max_{k≤n} v_k / a_n² ≤ ε² + L_n(ε)` a.s. -/
theorem sol_q1_max_le (h : Setting P ℱ M a V) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, maxNormVar P ℱ M a n ω ≤ ε ^ 2 + lindeberg P ℱ M a ε n ω := by
  have ha := h.a_pos n hn
  have hpos : 0 < (a n) ^ 2 := by positivity
  have h1 := ae_all_iff.mpr fun k => h.condVar_le_small_tail (ε * a n) (by positivity) k
  have h2 := ae_all_iff.mpr fun k => condTail_nonneg (P := P) (ℱ := ℱ) (M := M) (ε * a n) k
  filter_upwards [h1, h2] with ω h1ω h2ω
  have hne : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
  simp only [maxNormVar, hne, ↓reduceDIte]
  apply Finset.sup'_le
  intro k hk
  have hsum : condTail P ℱ M (ε * a n) k ω ≤
      ∑ j ∈ Finset.Icc 1 n, condTail P ℱ M (ε * a n) j ω :=
    Finset.single_le_sum (f := fun j => condTail P ℱ M (ε * a n) j ω) (fun j _ => h2ω j) hk
  rw [div_le_iff₀ hpos]
  have e : (ε ^ 2 + lindeberg P ℱ M a ε n ω) * (a n) ^ 2 =
      (ε * a n) ^ 2 + ∑ j ∈ Finset.Icc 1 n, condTail P ℱ M (ε * a n) j ω := by
    simp only [lindeberg]; field_simp
  rw [e]
  linarith [h1ω k]

/-- Solution lines 750–756: for `η > 0` and `ε² < η/2`,
`P(max_{k≤n} v_k/a_n² > η) ≤ P(L_n(ε) > η/2) → 0`. -/
theorem sol_q1_prob_bound (h : Setting P ℱ M a V) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεη : ε ^ 2 < η / 2) :
    (∀ n, 1 ≤ n → P.real {ω | η < maxNormVar P ℱ M a n ω} ≤
        P.real {ω | η / 2 < lindeberg P ℱ M a ε n ω}) ∧
      Tendsto (fun n => P.real {ω | η / 2 < lindeberg P ℱ M a ε n ω}) atTop (𝓝 0) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · apply measureReal_mono_ae'
    filter_upwards [sol_q1_max_le h hε hn] with ω hω hmem
    change η < _ at hmem
    linarith
  · have hL := h.hL ε hε
    rw [tendstoInMeasure_iff_measureReal_dist] at hL
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => measureReal_mono ?_)
      (hL (η / 2) (by linarith))
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
    exact hω.le.trans (le_abs_self _)

/-- **Question 1, second part** (line 304): `max_{1≤k≤n} v_k / a_n² → 0` in probability. -/
theorem q1_max_tendsto (h : Setting P ℱ M a V) :
    TendstoInMeasure P (maxNormVar P ℱ M a) atTop 0 := by
  rw [tim_zero_iff]
  intro η hη
  set ε := Real.sqrt η / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hε2 : ε ^ 2 = η / 9 := by rw [hεdef, div_pow, Real.sq_sqrt hη.le]; norm_num
  have hb := sol_q1_prob_bound h (η := η / 2) (ε := ε) (by linarith) hε (by rw [hε2]; linarith)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hb.2
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine le_trans ?_ (hb.1 n hn)
  apply measureReal_mono_ae'
  have h0 : ∀ᵐ ω ∂P, 0 ≤ maxNormVar P ℱ M a n ω := by
    filter_upwards [condVar_nonneg (P := P) (ℱ := ℱ) (M := M) 1] with ω hω
    have hne : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
    simp only [maxNormVar, hne, ↓reduceDIte]
    exact le_trans (div_nonneg (hω) (sq_nonneg _))
      (Finset.le_sup' (fun k => condVar P ℱ M k ω / (a n) ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  filter_upwards [h0] with ω hω hmem
  simp only [Real.norm_eq_abs, abs_of_nonneg hω] at hmem
  linarith

/-! ### Question 2 -/

theorem Setting.measurable_charIncr (h : Setting P ℱ M a V) (t : ℝ) (n k : ℕ) :
    Measurable (charIncr M a t n k) := by
  unfold charIncr
  have := h.measurable_incr k
  fun_prop

theorem norm_charIncr (t : ℝ) (n k : ℕ) (ω : Ω) : ‖charIncr M a t n k ω‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem Setting.integrable_charIncr (h : Setting P ℱ M a V) (t : ℝ) (n k : ℕ) :
    Integrable (charIncr M a t n k) P :=
  (integrable_const (1 : ℝ)).mono' (h.measurable_charIncr t n k).aestronglyMeasurable
    (.of_forall fun ω => le_of_eq (norm_charIncr t n k ω))

/-- The conditional expectation of `e^{ix} - 1 - ix + x²/2`, `x = tΔ_k/a_n`, is `ρ_{n,k}(t)`
(uses `E(Δ_k | ℱ_{k-1}) = 0`). -/
theorem Setting.condExp_taylor_eq_rho (h : Setting P ℱ M a V) (t : ℝ) (n k : ℕ) :
    P[fun ω => cexp ((t * incr M k ω / a n : ℝ) * I) - 1 - ((t * incr M k ω / a n : ℝ) : ℂ) * I
        + (((t * incr M k ω / a n : ℝ) : ℂ)) ^ 2 / 2 | ℱ (k - 1)] =ᵐ[P] rho P ℱ M a t n k := by
  set x : Ω → ℝ := fun ω => t * incr M k ω / a n with hxdef
  have hx : x = (t / a n) • incr M k := by funext ω; simp [x, smul_eq_mul]; ring
  have hx2 : (fun ω => (x ω) ^ 2) = (t / a n) ^ 2 • (fun ω => (incr M k ω) ^ 2) := by
    funext ω; simp [x, smul_eq_mul]; ring
  have hxint : Integrable x P := by rw [hx]; exact (h.integrable_incr k).smul _
  have hx2int : Integrable (fun ω => (x ω) ^ 2) P := by
    rw [hx2]; exact (h.integrable_incr_sq k).smul _
  set E : Ω → ℂ := charIncr M a t n k
  set D : Ω → ℂ := fun ω => ((x ω : ℝ) : ℂ)
  set W : Ω → ℂ := fun ω => (((x ω) ^ 2 : ℝ) : ℂ)
  have hE : Integrable E P := h.integrable_charIncr t n k
  have hD : Integrable D P := Complex.ofRealCLM.integrable_comp hxint
  have hW : Integrable W P := Complex.ofRealCLM.integrable_comp hx2int
  have hg : (fun ω => cexp ((t * incr M k ω / a n : ℝ) * I) - 1 -
      ((t * incr M k ω / a n : ℝ) : ℂ) * I + (((t * incr M k ω / a n : ℝ) : ℂ)) ^ 2 / 2) =
      E - (fun _ => (1 : ℂ)) - I • D + (1 / 2 : ℂ) • W := by
    funext ω
    simp only [E, D, W, x, charIncr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hxm : P[x | ℱ (k - 1)] =ᵐ[P] 0 := by
    rw [hx]
    filter_upwards [condExp_smul (t / a n) (incr M k) (ℱ (k - 1)) (μ := P), h.condExp_incr k]
      with ω h1 h2
    rw [h1, Pi.smul_apply, h2]; simp
  have hDm : P[D | ℱ (k - 1)] =ᵐ[P] 0 := by
    filter_upwards [Complex.ofRealCLM.comp_condExp_comm hxint (m := ℱ (k - 1)), hxm] with ω h1 h2
    change Complex.ofRealCLM (P[x | ℱ (k - 1)] ω) = P[D | ℱ (k - 1)] ω at h1
    rw [← h1, h2]; simp
  have hx2m : P[fun ω => (x ω) ^ 2 | ℱ (k - 1)] =ᵐ[P] fun ω => t ^ 2 * condVar P ℱ M k ω / (a n) ^ 2 := by
    rw [hx2]
    filter_upwards [condExp_smul ((t / a n) ^ 2) (fun ω => (incr M k ω) ^ 2) (ℱ (k - 1)) (μ := P)]
      with ω h1
    rw [h1, Pi.smul_apply, smul_eq_mul]
    simp only [condVar]; ring
  have hWm : P[W | ℱ (k - 1)] =ᵐ[P] fun ω => ((t ^ 2 * condVar P ℱ M k ω / (a n) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Complex.ofRealCLM.comp_condExp_comm hx2int (m := ℱ (k - 1)), hx2m] with ω h1 h2
    change Complex.ofRealCLM (P[fun ω => (x ω) ^ 2 | ℱ (k - 1)] ω) = P[W | ℱ (k - 1)] ω at h1
    rw [← h1, h2]; rfl
  rw [hg]
  have h1 := condExp_add ((hE.sub (integrable_const (1 : ℂ))).sub (hD.smul I)) (hW.smul (1 / 2 : ℂ)) (ℱ (k - 1))
  have h2 := condExp_sub (hE.sub (integrable_const (1 : ℂ))) (hD.smul I) (ℱ (k - 1))
  have h3 := condExp_sub hE (integrable_const (1 : ℂ)) (ℱ (k - 1))
  have h4 := condExp_const (μ := P) (ℱ.le (k - 1)) (1 : ℂ)
  filter_upwards [h1, h2, h3, condExp_smul I D (ℱ (k - 1)) (μ := P), condExp_smul (1 / 2 : ℂ) W (ℱ (k - 1)) (μ := P),
    hDm, hWm] with ω h1ω h2ω h3ω h5ω h6ω hDω hWω
  rw [h1ω, Pi.add_apply, h2ω, Pi.sub_apply, h3ω, Pi.sub_apply, h5ω, h6ω, h4]
  simp only [Pi.smul_apply, smul_eq_mul, hDω, hWω, Pi.zero_apply, rho, phi, E]
  push_cast; ring

/-- Solution lines 765–772: since `E(Δ_k | ℱ_{k-1}) = 0`, under the admitted inequality,
`|ρ_{n,k}(t)| ≤ C E(t² Δ_k²/a_n² min{|tΔ_k/a_n|, 1} | ℱ_{k-1})` a.s. -/
theorem sol_q2_rho_le (h : Setting P ℱ M a V) {C : ℝ} (hC : TaylorRemainderHyp C) (t : ℝ)
    (n k : ℕ) :
    ∀ᵐ ω ∂P, ‖rho P ℱ M a t n k ω‖ ≤ C * P[fun ω => t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 *
      min |t * incr M k ω / a n| 1 | ℱ (k - 1)] ω := by
  set g : Ω → ℂ := fun ω => cexp ((t * incr M k ω / a n : ℝ) * I) - 1 -
    ((t * incr M k ω / a n : ℝ) : ℂ) * I + (((t * incr M k ω / a n : ℝ) : ℂ)) ^ 2 / 2
  set u : Ω → ℝ := fun ω => t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 * min |t * incr M k ω / a n| 1
  have hmeas := h.measurable_incr k
  have hgm : Measurable g := by simp only [g]; fun_prop
  have hum : Measurable u := by simp only [u]; fun_prop
  have hgint : Integrable g P := by
    have hx : Integrable (fun ω => t * incr M k ω / a n) P :=
      ((h.integrable_incr k).const_mul t).div_const _
    have hx2 : Integrable (fun ω => (t * incr M k ω / a n) ^ 2) P := by
      have := (h.integrable_incr_sq k).const_mul (t ^ 2 / (a n) ^ 2)
      refine this.congr (.of_forall fun ω => ?_); simp only; ring
    have := ((((h.integrable_charIncr t n k).sub (integrable_const (1 : ℂ))).sub
      ((Complex.ofRealCLM.integrable_comp hx).mul_const I)).add
      ((Complex.ofRealCLM.integrable_comp hx2).div_const 2))
    refine this.congr (.of_forall fun ω => ?_)
    simp [g, charIncr]
  have huint : Integrable u P := by
    refine ((h.integrable_incr_sq k).const_mul (t ^ 2 / (a n) ^ 2)).mono'
      hum.aestronglyMeasurable (.of_forall fun ω => ?_)
    simp only [u, Real.norm_eq_abs]
    have h0 : 0 ≤ t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg h0 (le_min (abs_nonneg _) zero_le_one))]
    calc t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 * min |t * incr M k ω / a n| 1
        ≤ t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h0
      _ = _ := by ring
  have hA := h.condExp_taylor_eq_rho t n k
  have hB := norm_condExp_le (μ := P) (m := ℱ (k - 1)) g
  have hCm := condExp_mono (m := ℱ (k - 1)) hgint.norm (huint.const_mul C)
    (.of_forall fun ω => by
      have := hC (t * incr M k ω / a n)
      simp only [g, u]
      refine this.trans (le_of_eq ?_)
      ring)
  have hD := condExp_smul (𝕜 := ℝ) C u (ℱ (k - 1)) (μ := P)
  filter_upwards [hA, hB, hCm, hD] with ω hAω hBω hCω hDω
  rw [← hAω]
  refine hBω.trans (hCω.trans (le_of_eq ?_))
  change P[C • u | ℱ (k - 1)] ω = _
  rw [hDω]; rfl

/-- Pointwise splitting used in solution lines 775–779. -/
theorem split_small_large (t D b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    t ^ 2 * D ^ 2 / b ^ 2 * min |t * D / b| 1 ≤
      |t| ^ 3 * ε * (D ^ 2 / b ^ 2) + t ^ 2 * (martingaleCltTailSquare (ε * b) D / b ^ 2) := by
  have h0 : 0 ≤ t ^ 2 * D ^ 2 / b ^ 2 := by positivity
  have ht3 : |t| ^ 3 = t ^ 2 * |t| := by rw [← sq_abs t]; ring
  unfold martingaleCltTailSquare
  split_ifs with hD
  · have h1 := mul_le_mul_of_nonneg_left (min_le_right |t * D / b| 1) h0
    have h2 : 0 ≤ |t| ^ 3 * ε * (D ^ 2 / b ^ 2) := by positivity
    have : t ^ 2 * (D ^ 2 / b ^ 2) = t ^ 2 * D ^ 2 / b ^ 2 * 1 := by ring
    linarith
  · push Not at hD
    have hDb : |D| / b ≤ ε := by rw [div_le_iff₀ hb]; linarith
    have hx : |t * D / b| ≤ |t| * ε := by
      rw [abs_div, abs_mul, abs_of_pos hb, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hDb (abs_nonneg t)
    have h1 := mul_le_mul_of_nonneg_left ((min_le_left |t * D / b| 1).trans hx) h0
    rw [zero_div, mul_zero, add_zero, ht3]
    calc _ ≤ t ^ 2 * D ^ 2 / b ^ 2 * (|t| * ε) := h1
      _ = _ := by ring

/-- Solution lines 775–779: for a constant `C_t` depending only on `t` (and on the admitted
constant `C`), for every `ε > 0` and `n ≥ 1`, `R_n(t) ≤ C_t (ε V_n + L_n(ε))` a.s. -/
theorem sol_q2_R_le (h : Setting P ℱ M a V) {C : ℝ} (hC : TaylorRemainderHyp C) (t : ℝ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ ε : ℝ, 0 < ε → ∀ n, 1 ≤ n → ∀ᵐ ω ∂P,
      remR P ℱ M a t n ω ≤ Ct * (ε * normBracket P ℱ M a n ω + lindeberg P ℱ M a ε n ω) := by
  have hC0 := hC.nonneg
  refine ⟨C * (|t| ^ 3 + t ^ 2), by positivity, fun ε hε n hn => ?_⟩
  have ha := h.a_pos n hn
  have hpos : 0 < (a n) ^ 2 := by positivity
  -- per-k bound
  have hk : ∀ k, ∀ᵐ ω ∂P, ‖rho P ℱ M a t n k ω‖ ≤
      C * (|t| ^ 3 * ε * (condVar P ℱ M k ω / (a n) ^ 2) +
        t ^ 2 * (condTail P ℱ M (ε * a n) k ω / (a n) ^ 2)) := by
    intro k
    have hmeas := h.measurable_incr k
    have hT := martingaleCltTailSquare_integrable P (incr M k) hmeas (h.memLp_incr k) (ε * a n)
    have hS := h.integrable_incr_sq k
    set c1 := |t| ^ 3 * ε / (a n) ^ 2
    set c2 := t ^ 2 / (a n) ^ 2
    have hmono := condExp_mono (m := ℱ (k - 1))
      (f := fun ω => t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 * min |t * incr M k ω / a n| 1)
      (g := c1 • (fun ω => (incr M k ω) ^ 2) +
        c2 • (fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω)))
      (by
        refine (hS.const_mul (t ^ 2 / (a n) ^ 2)).mono' (by fun_prop) (.of_forall fun ω => ?_)
        simp only [Real.norm_eq_abs]
        have h0 : 0 ≤ t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 := by positivity
        rw [abs_of_nonneg (mul_nonneg h0 (le_min (abs_nonneg _) zero_le_one))]
        calc _ ≤ t ^ 2 * (incr M k ω) ^ 2 / (a n) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) h0
          _ = _ := by ring)
      ((hS.smul c1).add (hT.smul c2))
      (.of_forall fun ω => by
        have := split_small_large t (incr M k ω) (a n) ε ha hε
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, c2]
        refine this.trans (le_of_eq ?_)
        ring)
    have hadd := condExp_add (hS.smul c1) (hT.smul c2) (ℱ (k - 1))
    filter_upwards [sol_q2_rho_le h hC t n k, hmono, hadd,
      condExp_smul c1 (fun ω => (incr M k ω) ^ 2) (ℱ (k - 1)) (μ := P),
      condExp_smul c2 (fun ω => martingaleCltTailSquare (ε * a n) (incr M k ω)) (ℱ (k - 1)) (μ := P)]
      with ω h1 h2 h3 h4 h5
    refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) hC0)
    rw [h3, Pi.add_apply, h4, h5]
    simp only [Pi.smul_apply, smul_eq_mul, c1, c2, condVar, condTail]
    ring
  have hall := ae_all_iff.mpr hk
  filter_upwards [hall, normBracket_nonneg_ae (P := P) (ℱ := ℱ) (M := M) (a := a),
    lindeberg_nonneg_ae (P := P) (ℱ := ℱ) (M := M) (a := a) ε] with ω hω hV hL
  have hsum : remR P ℱ M a t n ω ≤ C * (|t| ^ 3 * ε * normBracket P ℱ M a n ω +
      t ^ 2 * lindeberg P ℱ M a ε n ω) := by
    refine (Finset.sum_le_sum fun k _ => hω k).trans (le_of_eq ?_)
    simp only [normBracket, bracket, lindeberg, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_div]
    ring
  refine hsum.trans ?_
  have := hV n; have := hL n
  have h1 : |t| ^ 3 * ε * normBracket P ℱ M a n ω ≤
      (|t| ^ 3 + t ^ 2) * (ε * normBracket P ℱ M a n ω) := by
    have : 0 ≤ t ^ 2 * (ε * normBracket P ℱ M a n ω) := by positivity
    nlinarith
  have h2 : t ^ 2 * lindeberg P ℱ M a ε n ω ≤ (|t| ^ 3 + t ^ 2) * lindeberg P ℱ M a ε n ω := by
    have : 0 ≤ |t| ^ 3 * lindeberg P ℱ M a ε n ω := by positivity
    nlinarith
  calc C * (|t| ^ 3 * ε * normBracket P ℱ M a n ω + t ^ 2 * lindeberg P ℱ M a ε n ω)
      ≤ C * ((|t| ^ 3 + t ^ 2) * (ε * normBracket P ℱ M a n ω) +
          (|t| ^ 3 + t ^ 2) * lindeberg P ℱ M a ε n ω) := by gcongr
    _ = _ := by ring

theorem remR_nonneg (t : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ remR P ℱ M a t n ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **Question 2** (lines 306–314) and solution lines 781–786: under the admitted inequality
(hypothesis `hC`), `R_n(t) → 0` in probability. -/
theorem q2_R_tendsto (h : Setting P ℱ M a V) {C : ℝ} (hC : TaylorRemainderHyp C) (t : ℝ) :
    TendstoInMeasure P (remR P ℱ M a t) atTop 0 := by
  obtain ⟨Ct, hCt, hR⟩ := sol_q2_R_le h hC t
  rw [tim_zero_iff]
  intro η hη
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨A, hA⟩ := q1_tight h (δ / 2) (by linarith)
  set A' := |A| + 1
  have hA' : 0 < A' := by positivity
  set ε := η / (4 * (Ct + 1) * A')
  have hε : 0 < ε := by positivity
  set β := η / (2 * (Ct + 1))
  have hβ : 0 < β := by positivity
  have hL := h.hL ε hε
  rw [tendstoInMeasure_iff_measureReal_dist] at hL
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hL β hβ).eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | η ≤ ‖remR P ℱ M a t n ω‖} ≤ᵐ[P]
      ({ω | A < |normBracket P ℱ M a n ω|} ∪
        {ω | β ≤ dist (lindeberg P ℱ M a ε n ω) ((0 : Ω → ℝ) ω)}) := by
    filter_upwards [hR ε hε n hn1, normBracket_nonneg_ae (P := P) (ℱ := ℱ) (M := M) (a := a)]
      with ω hω hV hmem
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs,
      abs_of_nonneg (remR_nonneg t n ω), Pi.zero_apply, Real.dist_eq, sub_zero] at hmem ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hVA : normBracket P ℱ M a n ω ≤ A' := by
      have := le_abs_self (normBracket P ℱ M a n ω)
      have := le_abs_self A
      simp only [A']; linarith
    have hLb : lindeberg P ℱ M a ε n ω < β := lt_of_le_of_lt (le_abs_self _) h2
    have e1 : Ct * (ε * A') = Ct / (Ct + 1) * (η / 4) := by
      simp only [ε]; field_simp
    have e2 : Ct * β = Ct / (Ct + 1) * (η / 2) := by
      simp only [β]; field_simp
    have hc : Ct / (Ct + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hc0 : 0 ≤ Ct / (Ct + 1) := by positivity
    have h3 : Ct * (ε * normBracket P ℱ M a n ω) ≤ Ct * (ε * A') := by gcongr
    have h4 : Ct * lindeberg P ℱ M a ε n ω ≤ Ct * β := by gcongr
    have h5 : Ct * (ε * normBracket P ℱ M a n ω + lindeberg P ℱ M a ε n ω) < η := by
      rw [mul_add]
      nlinarith
    linarith
  calc P.real {ω | η ≤ ‖remR P ℱ M a t n ω‖}
      ≤ P.real ({ω | A < |normBracket P ℱ M a n ω|} ∪
          {ω | β ≤ dist (lindeberg P ℱ M a ε n ω) ((0 : Ω → ℝ) ω)}) := measureReal_mono_ae' hsub
    _ ≤ _ := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hA n) (hN n hnN)
    _ = δ := by ring

/-- Question 2 without the admitted inequality as a hypothesis (it holds with `C = 1`). -/
theorem q2_R_tendsto' (h : Setting P ℱ M a V) (t : ℝ) :
    TendstoInMeasure P (remR P ℱ M a t) atTop 0 :=
  q2_R_tendsto h taylorRemainderHyp_one t

/-! ### Question 3 -/

/-- Solution lines 788–792: `a_n^{-4} Σ v_k² ≤ (max_{k≤n} v_k/a_n²) V_n` a.s. -/
theorem sol_q3_bound (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, sumSq P ℱ M a n ω ≤ maxNormVar P ℱ M a n ω * normBracket P ℱ M a n ω := by
  filter_upwards [ae_condVar_nonneg (P := P) (ℱ := ℱ) (M := M)] with ω hω
  have hne : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
  have e1 : sumSq P ℱ M a n ω = ∑ k ∈ Finset.Icc 1 n,
      (condVar P ℱ M k ω / (a n) ^ 2) * (condVar P ℱ M k ω / (a n) ^ 2) := by
    simp only [sumSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have e2 : maxNormVar P ℱ M a n ω * normBracket P ℱ M a n ω = ∑ k ∈ Finset.Icc 1 n,
      maxNormVar P ℱ M a n ω * (condVar P ℱ M k ω / (a n) ^ 2) := by
    simp only [normBracket, bracket, ← Finset.mul_sum, Finset.sum_div]
  rw [e1, e2]
  refine Finset.sum_le_sum fun k hk => ?_
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (hω k) (sq_nonneg _))
  simp only [maxNormVar, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k => condVar P ℱ M k ω / (a n) ^ 2) hk

/-- Solution lines 794–795: the product of a sequence tending to `0` in probability by a tight
sequence tends to `0` in probability. -/
theorem tim_mul_tight (X Y : ℕ → Ω → ℝ) (hX : TendstoInMeasure P X atTop 0)
    (hY : TightSeq P Y) : TendstoInMeasure P (fun n ω => X n ω * Y n ω) atTop 0 := by
  rw [tim_zero_iff] at hX ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨A, hA⟩ := hY (δ / 2) (by linarith)
  set A' := |A| + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hX (ε / A') (by positivity)).eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc P.real {ω | ε ≤ ‖X n ω * Y n ω‖}
      ≤ P.real ({ω | A < |Y n ω|} ∪ {ω | ε / A' ≤ ‖X n ω‖}) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs, abs_mul] at hω ⊢
        by_contra hcon
        push Not at hcon
        have hYA : |Y n ω| ≤ A' := by have := le_abs_self A; simp only [A']; linarith
        have : |X n ω| * |Y n ω| < ε := by
          calc |X n ω| * |Y n ω| ≤ |X n ω| * A' :=
                mul_le_mul_of_nonneg_left hYA (abs_nonneg _)
            _ < ε / A' * A' := by gcongr; exact hcon.2
            _ = ε := by field_simp
        linarith
    _ ≤ _ := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hA n) (hN n hn)
    _ = δ := by ring

theorem sumSq_nonneg (n : ℕ) (ω : Ω) : 0 ≤ sumSq P ℱ M a n ω := by
  unfold sumSq
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Question 3** (lines 315–316): `a_n^{-4} Σ_{k=1}^n v_k² → 0` in probability. -/
theorem q3_sumSq_tendsto (h : Setting P ℱ M a V) :
    TendstoInMeasure P (sumSq P ℱ M a) atTop 0 := by
  refine tim_of_norm_le _ (fun n ω => maxNormVar P ℱ M a n ω * normBracket P ℱ M a n ω) ?_
    (tim_mul_tight _ _ (q1_max_tendsto h) (q1_tight h))
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [sol_q3_bound (P := P) (ℱ := ℱ) (M := M) (a := a) n hn] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sumSq_nonneg n ω)]
  exact hω

/-! ### Question 4 -/

/-- Solution lines 797–798 (and the first claim of question 4, line 320): `|φ_{n,k}(t)| ≤ 1`
a.s., by conditional Jensen. -/
theorem q4_phi_norm_le_one (t : ℝ) (n k : ℕ) : ∀ᵐ ω ∂P, ‖phi P ℱ M a t n k ω‖ ≤ 1 := by
  have h1 := norm_condExp_le (μ := P) (m := ℱ (k - 1)) (charIncr M a t n k)
  have e : (fun ω => ‖charIncr M a t n k ω‖) = fun _ => (1 : ℝ) := by
    funext ω; exact norm_charIncr t n k ω
  rw [e, condExp_const (ℱ.le (k - 1))] at h1
  exact h1

/-- Solution lines 798–801: `φ_{n,k}(t) = 1 - b_{n,k} + ρ_{n,k}(t)`. -/
theorem sol_q4_phi_eq (t : ℝ) (n k : ℕ) (ω : Ω) :
    phi P ℱ M a t n k ω = 1 - (bnk P ℱ M a t n k ω : ℂ) + rho P ℱ M a t n k ω := by
  simp only [rho, bnk]; ring

theorem bnk_nonneg_ae (t : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, ∀ k, 0 ≤ bnk P ℱ M a t n k ω := by
  filter_upwards [ae_condVar_nonneg (P := P) (ℱ := ℱ) (M := M)] with ω hω k
  unfold bnk
  have := hω k
  positivity

/-- Solution lines 804–812: the telescoping estimate, with `|φ_{n,k}| ≤ 1` and
`e^{-b_{n,k}} ≤ 1`:
`|Π φ_{n,k} - Π e^{-b_{n,k}}| ≤ Σ |φ_{n,k} - e^{-b_{n,k}}| ≤ R_n(t) + ½ Σ b_{n,k}²
  = R_n(t) + t⁴/(8a_n⁴) Σ v_k²` a.s. -/
theorem sol_q4_telescoping (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P,
      ‖∏ k ∈ Finset.Icc 1 n, phi P ℱ M a t n k ω -
          ∏ k ∈ Finset.Icc 1 n, (Real.exp (-bnk P ℱ M a t n k ω) : ℂ)‖ ≤
        ∑ k ∈ Finset.Icc 1 n, ‖phi P ℱ M a t n k ω - Real.exp (-bnk P ℱ M a t n k ω)‖ ∧
      ∑ k ∈ Finset.Icc 1 n, ‖phi P ℱ M a t n k ω - Real.exp (-bnk P ℱ M a t n k ω)‖ ≤
        remR P ℱ M a t n ω + 1 / 2 * ∑ k ∈ Finset.Icc 1 n, (bnk P ℱ M a t n k ω) ^ 2 ∧
      remR P ℱ M a t n ω + 1 / 2 * ∑ k ∈ Finset.Icc 1 n, (bnk P ℱ M a t n k ω) ^ 2 =
        remR P ℱ M a t n ω + t ^ 4 / (8 * (a n) ^ 4) *
          ∑ k ∈ Finset.Icc 1 n, (condVar P ℱ M k ω) ^ 2 := by
  have hphi := ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M) (a := a)
    t n k
  filter_upwards [hphi, bnk_nonneg_ae (P := P) (ℱ := ℱ) (M := M) (a := a) t n] with ω hφ hb
  have hexp : ∀ k, ‖((Real.exp (-bnk P ℱ M a t n k ω) : ℝ) : ℂ)‖ ≤ 1 := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hb k])
  refine ⟨norm_prod_sub_prod_le _ _ _ (fun k _ => hφ k) (fun k _ => hexp k), ?_, ?_⟩
  · simp only [remR, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sol_q4_phi_eq t n k ω]
    have e : 1 - (bnk P ℱ M a t n k ω : ℂ) + rho P ℱ M a t n k ω -
        (Real.exp (-bnk P ℱ M a t n k ω) : ℂ) = rho P ℱ M a t n k ω -
        ((Real.exp (-bnk P ℱ M a t n k ω) - 1 + bnk P ℱ M a t n k ω : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := sol_q4_exp_bound (hb k)
    rw [abs_of_nonneg h0]
    linarith
  · congr 1
    simp only [bnk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **Question 4, bound** (lines 320–321): `|φ_{n,k}(t)| ≤ 1` (all `k`, a.s.) and
`|P_{n,n}(t) - exp(-t²V_n/2)| ≤ R_n(t) + t⁴/(8a_n⁴) Σ_{k=1}^n v_k²` a.s. -/
theorem q4_bound (t : ℝ) (n : ℕ) :
    (∀ k, ∀ᵐ ω ∂P, ‖phi P ℱ M a t n k ω‖ ≤ 1) ∧
    ∀ᵐ ω ∂P, ‖prodPhi P ℱ M a t n n ω - (Real.exp (-(t ^ 2 / 2 * normBracket P ℱ M a n ω)) : ℂ)‖
      ≤ remR P ℱ M a t n ω + t ^ 4 / (8 * (a n) ^ 4) *
          ∑ k ∈ Finset.Icc 1 n, (condVar P ℱ M k ω) ^ 2 := by
  refine ⟨fun k => q4_phi_norm_le_one t n k, ?_⟩
  filter_upwards [sol_q4_telescoping (P := P) (ℱ := ℱ) (M := M) (a := a) t n] with ω ⟨h1, h2, h3⟩
  have e : ∏ k ∈ Finset.Icc 1 n, ((Real.exp (-bnk P ℱ M a t n k ω) : ℝ) : ℂ) =
      ((Real.exp (-(t ^ 2 / 2 * normBracket P ℱ M a n ω)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    simp only [bnk, normBracket, bracket, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [prodPhi, ← e, ← h3]
  exact h1.trans h2

/-- Solution lines 814–817: `P_{n,n}(t) - e^{-t²V_n/2} → 0` in probability (under the admitted
inequality `hC`). -/
theorem sol_q4_diff_tendsto (h : Setting P ℱ M a V) {C : ℝ} (hC : TaylorRemainderHyp C) (t : ℝ) :
    TendstoInMeasure P (fun n ω => prodPhi P ℱ M a t n n ω -
      (Real.exp (-(t ^ 2 / 2 * normBracket P ℱ M a n ω)) : ℂ)) atTop 0 := by
  refine tim_of_norm_le _ (fun n ω => remR P ℱ M a t n ω + t ^ 4 / 8 * sumSq P ℱ M a n ω)
    (Eventually.of_forall fun n => ?_) (tim_add _ _ (q2_R_tendsto h hC t)
      (tim_const_mul (t ^ 4 / 8) _ (q3_sumSq_tendsto h)))
  filter_upwards [(q4_bound (P := P) (ℱ := ℱ) (M := M) (a := a) t n).2] with ω hω
  refine hω.trans (le_of_eq ?_)
  simp only [sumSq]
  ring

theorem measurable_phi (t : ℝ) (n k : ℕ) : Measurable (phi P ℱ M a t n k) :=
  (stronglyMeasurable_condExp.mono (ℱ.le (k - 1))).measurable

theorem measurable_prodPhi (t : ℝ) (n j : ℕ) : Measurable (prodPhi P ℱ M a t n j) := by
  unfold prodPhi
  exact Finset.measurable_prod _ fun k _ => measurable_phi t n k

theorem measurable_qlim (h : Setting P ℱ M a V) (t : ℝ) : Measurable (qlim V t) := by
  have hV : Measurable V := h.V_measurable.mono (ℱ.le 0) le_rfl
  unfold qlim
  fun_prop

/-- **Question 4, limit** (line 322) and solution lines 819–821: `P_{n,n}(t) → q(t)` in
probability (under the admitted inequality `hC`). -/
theorem q4_prod_tendsto (h : Setting P ℱ M a V) {C : ℝ} (hC : TaylorRemainderHyp C) (t : ℝ) :
    TendstoInMeasure P (fun n => prodPhi P ℱ M a t n n) atTop (fun ω => (qlim V t ω : ℂ)) := by
  rw [tim_sub_iff]
  have hVV : TendstoInMeasure P (fun n ω => normBracket P ℱ M a n ω - V ω) atTop 0 :=
    (tim_sub_iff _ _).mp h.hV
  have h2 : TendstoInMeasure P (fun n ω => ((Real.exp (-(t ^ 2 / 2 * normBracket P ℱ M a n ω))
      : ℝ) : ℂ) - (qlim V t ω : ℂ)) atTop 0 := by
    refine tim_of_norm_le _ (fun n ω => t ^ 2 / 2 * ‖normBracket P ℱ M a n ω - V ω‖)
      (Eventually.of_forall fun n => ?_) (tim_const_mul _ _ (tim_norm _ hVV))
    filter_upwards [normBracket_nonneg_ae (P := P) (ℱ := ℱ) (M := M) (a := a), h.V_nonneg]
      with ω hn hV
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, qlim]
    refine (abs_exp_neg_sub_exp_neg_le (by have := hn n; positivity)
      (by have : 0 ≤ V ω := hV; positivity)).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have := tim_add _ _ (sol_q4_diff_tendsto h hC t) h2
  refine this.congr_left fun n => .of_forall fun ω => ?_
  simp only; ring

/-- Bounded convergence in probability implies `L¹` convergence. -/
theorem integral_tendsto_zero_of_bdd (X : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ n, Measurable (X n)) (hb : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω ∧ X n ω ≤ c)
    (hX : TendstoInMeasure P X atTop 0) : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
  rw [tim_zero_iff] at hX
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hX (δ / 2) (by linarith)).eventually (gt_mem_nhds (show 0 < δ / (2 * (c + 1)) by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  set s := {ω | δ / 2 ≤ ‖X n ω‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const (hm n).norm
  have hXint : Integrable (X n) P := (integrable_const c).mono' (hm n).aestronglyMeasurable
    (by filter_upwards [hb n] with ω hω; rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have h0 : 0 ≤ ∫ ω, X n ω ∂P := integral_nonneg_of_ae (by filter_upwards [hb n] with ω hω; exact hω.1)
  have hle : ∫ ω, X n ω ∂P ≤ ∫ ω, (δ / 2 + s.indicator (fun _ => c) ω) ∂P := by
    refine integral_mono_ae hXint ((integrable_const _).add
      ((integrable_const c).indicator hs)) ?_
    filter_upwards [hb n] with ω hω
    by_cases hmem : ω ∈ s
    · rw [Set.indicator_of_mem hmem]; linarith [hω.2]
    · rw [Set.indicator_of_notMem hmem]
      simp only [s, Set.mem_ofPred_eq, not_le, Real.norm_eq_abs] at hmem
      linarith [le_abs_self (X n ω)]
  rw [integral_add (integrable_const _) ((integrable_const c).indicator hs), integral_const,
    integral_indicator_const c hs] at hle
  simp only [probReal_univ, smul_eq_mul, one_mul] at hle
  have hP := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have : P.real s * c ≤ δ / (2 * (c + 1)) * c := mul_le_mul_of_nonneg_right hP.le hc
  have e : δ / (2 * (c + 1)) * c < δ / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem norm_prodPhi_le_one_ae (t : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j, ‖prodPhi P ℱ M a t n j ω‖ ≤ 1 := by
  filter_upwards [ae_all_iff.mpr fun k => q4_phi_norm_le_one (P := P) (ℱ := ℱ) (M := M)
    (a := a) t n k] with ω hω j
  rw [prodPhi, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hω k)

theorem qlim_pos (t : ℝ) (ω : Ω) : 0 < qlim V t ω := Real.exp_pos _

theorem qlim_le_one (h : Setting P ℱ M a V) (t : ℝ) : ∀ᵐ ω ∂P, qlim V t ω ≤ 1 := by
  filter_upwards [h.V_nonneg] with ω hω
  have : 0 ≤ V ω := hω
  exact Real.exp_le_one_iff.mpr (by have := sq_nonneg t; nlinarith)

/-- Solution lines 821–823: `|P_{n,n}(t) - q(t)| ≤ 2` a.s., hence the convergence of
question 4 also holds in `L¹`. -/
theorem sol_q4_L1 (h : Setting P ℱ M a V) (t : ℝ) :
    (∀ n, ∀ᵐ ω ∂P, ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ ≤ 2) ∧
    Tendsto (fun n => ∫ ω, ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ ∂P) atTop (𝓝 0) := by
  have hb : ∀ n, ∀ᵐ ω ∂P, ‖prodPhi P ℱ M a t n n ω - (qlim V t ω : ℂ)‖ ≤ 2 := fun n => by
    filter_upwards [norm_prodPhi_le_one_ae (P := P) (ℱ := ℱ) (M := M) (a := a) t n,
      qlim_le_one h t] with ω h1 h2
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qlim_pos t ω)]
    linarith [h1 n]
  refine ⟨hb, integral_tendsto_zero_of_bdd _ (c := 2) (by norm_num) (fun n => ?_) (fun n => ?_) ?_⟩
  · exact ((measurable_prodPhi t n n).sub
      (Complex.measurable_ofReal.comp (measurable_qlim h t))).norm
  · filter_upwards [hb n] with ω hω; exact ⟨norm_nonneg _, hω⟩
  · exact tim_norm _ ((tim_sub_iff _ _).mp (q4_prod_tendsto h taylorRemainderHyp_one t))

end Questions

end ProSto.Exams.P2627Ex5
