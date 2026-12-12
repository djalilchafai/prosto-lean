import ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLTStable
import ProSto.Basics.StableLevyAlmostEverywhereContinuousMapping
import ProSto.Basics.SourceSlutskyCorollaries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Partiel 2026–2027, exercise « TLC martingale avec variance limite aléatoire » (part a, 3)

Source: `partiel-prosto-2026-2027.tex`, statement lines 347–353 (questions 8 and 9).
Setting and notation: `ProSto.Exams.SourceV2Partiel2627Ex5aMartingaleCLT`.

* "`(M_n/a_n, V_n) → (√V Z, V)` en loi, où `Z ∼ N(0,1)` est indépendante de `V`": the limit is
  realized on an arbitrary probability space `(Ω', P')` carrying `V'` with the law of `V` and
  `Z' ∼ N(0,1)` independent of `V'` (convergence in law only involves the law of the limit);
  such a pair exists (`q8_limit_exists`, product construction).
* Question 9: the "convention arbitraire sur `{V_n = 0}`" is an arbitrary measurable random
  variable `conv n` used on `{V_n = 0}`.
* Convergence in law is Mathlib's `TendstoInDistribution`; the characteristic functions on
  `ℝ²` are taken on `WithLp 2 (ℝ × ℝ)` (Lévy's theorem `TendstoInDistribution.of_tendsto_charFun`).
-/

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal Topology NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section
namespace ProSto.Exams.P2627Ex5

open ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem norm_cexp_sub_cexp_le (x y : ℝ) : ‖cexp (x * I) - cexp (y * I)‖ ≤ |x - y| := by
  have e : cexp (x * I) - cexp (y * I) = cexp (y * I) * (cexp (((x - y : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_cexp_sub_one_le _

section Questions

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
  {a : ℕ → ℝ} {V : Ω → ℝ}

theorem Setting.measurable_M (h : Setting P ℱ M a V) (n : ℕ) : Measurable (M n) :=
  ((h.martingale.1 n).mono (ℱ.le n)).measurable

/-- Joint characteristic function of `(M_n/a_n, V_n)` (proof of question 8). -/
theorem q8_charFun_tendsto (h : Setting P ℱ M a V) (s u : ℝ) :
    Tendsto (fun n => ∫ ω, cexp (((s * (M n ω / a n) + u * normBracket P ℱ M a n ω : ℝ)) * I) ∂P)
      atTop (𝓝 (∫ ω, cexp ((u * V ω : ℝ) * I) * (Real.exp (-(s ^ 2 * V ω / 2)) : ℂ) ∂P)) := by
  have hVm := h.measurable_V
  set Y : Ω → ℂ := fun ω => cexp ((u * V ω : ℝ) * I)
  have hYm : StronglyMeasurable[ℱ 0] Y :=
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_const.mul h.V_measurable)).mul_const I)).stronglyMeasurable
  have h7 := q7_limit h s Y hYm (c := 1) (.of_forall fun ω => le_of_eq
    (Complex.norm_exp_ofReal_mul_I _))
  set G : ℕ → Ω → ℝ := fun n ω =>
    ‖cexp ((u * normBracket P ℱ M a n ω : ℝ) * I) - cexp ((u * V ω : ℝ) * I)‖
  have hGm : ∀ n, Measurable (G n) := fun n => by
    have := measurable_normBracket P ℱ M a n
    simp only [G]; fun_prop
  have hG : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 0) := by
    refine integral_tendsto_zero_of_bdd G (c := 2) (by norm_num) hGm (fun n => .of_forall
      fun ω => ⟨norm_nonneg _, ?_⟩) ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    · have hVV := tim_norm _ ((tim_sub_iff _ _).mp h.hV)
      refine tim_of_norm_le G _ (Eventually.of_forall fun n => .of_forall fun ω => ?_)
        (tim_const_mul |u| _ hVV)
      simp only [G, norm_norm]
      refine (norm_cexp_sub_cexp_le _ _).trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, Real.norm_eq_abs]
  have hdiff : Tendsto (fun n =>
      (∫ ω, cexp (((s * (M n ω / a n) + u * normBracket P ℱ M a n ω : ℝ)) * I) ∂P) -
        ∫ ω, Y ω * cexp ((s * M n ω / a n : ℝ) * I) ∂P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hG
    have hMm := h.measurable_M n
    have hNm := measurable_normBracket P ℱ M a n
    have i1 : Integrable (fun ω => cexp (((s * (M n ω / a n) +
        u * normBracket P ℱ M a n ω : ℝ)) * I)) P :=
      integrable_of_bdd (by fun_prop) 1 (.of_forall fun ω => le_of_eq
        (Complex.norm_exp_ofReal_mul_I _))
    have i2 : Integrable (fun ω => Y ω * cexp ((s * M n ω / a n : ℝ) * I)) P :=
      integrable_of_bdd (by simp only [Y]; fun_prop) 1 (.of_forall fun ω => by
        simp only [Y, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; rfl)
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e : cexp (((s * (M n ω / a n) + u * normBracket P ℱ M a n ω : ℝ)) * I) -
        Y ω * cexp ((s * M n ω / a n : ℝ) * I) =
        (cexp ((u * normBracket P ℱ M a n ω : ℝ) * I) - cexp ((u * V ω : ℝ) * I)) *
          cexp ((s * M n ω / a n : ℝ) * I) := by
      simp only [Y]
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      push_cast; ring_nf
    dsimp only
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have := hdiff.add h7
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The characteristic function of the limit `(√V Z, V)`, computed with the independence of
`Z ∼ N(0,1)` and `V`: `E e^{i(s√V Z + uV)} = E(e^{iuV} e^{-s²V/2})`. -/
theorem limit_integral (h : Setting P ℱ M a V) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (V' Z' : Ω' → ℝ) (hV' : Measurable V')
    (hZ' : Measurable Z') (hlawV : P'.map V' = P.map V) (hlawZ : P'.map Z' = gaussianReal 0 1)
    (hind : IndepFun V' Z' P') (s u : ℝ) :
    ∫ ω', cexp (((s * (Real.sqrt (V' ω') * Z' ω') + u * V' ω' : ℝ)) * I) ∂P' =
      ∫ ω, cexp ((u * V ω : ℝ) * I) * (Real.exp (-(s ^ 2 * V ω / 2)) : ℂ) ∂P := by
  have hVm := h.measurable_V
  set g : ℝ × ℝ → ℂ := fun p => cexp (((s * (Real.sqrt p.1 * p.2) + u * p.1 : ℝ)) * I)
  have hg : Continuous g := by simp only [g]; fun_prop
  have hpair : Measurable (fun ω' => (V' ω', Z' ω')) := hV'.prodMk hZ'
  have hmap : P'.map (fun ω' => (V' ω', Z' ω')) = (P.map V).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV'.aemeasurable hZ'.aemeasurable).mp hind,
      hlawV, hlawZ]
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).mpr inferInstance
  have h1 : ∫ ω', cexp (((s * (Real.sqrt (V' ω') * Z' ω') + u * V' ω' : ℝ)) * I) ∂P' =
      ∫ p, g p ∂((P.map V).prod (gaussianReal 0 1)) := by
    rw [← hmap, integral_map hpair.aemeasurable hg.aestronglyMeasurable]
  have hgint : Integrable g ((P.map V).prod (gaussianReal 0 1)) :=
    integrable_of_bdd hg.aestronglyMeasurable 1 (.of_forall fun p => le_of_eq
      (Complex.norm_exp_ofReal_mul_I _))
  have hinner : ∀ v : ℝ, ∫ z, g (v, z) ∂(gaussianReal 0 1) =
      cexp ((u * v : ℝ) * I) * (Real.exp (-(s ^ 2 * (Real.sqrt v) ^ 2 / 2)) : ℂ) := by
    intro v
    have e : (fun z => g (v, z)) = fun z : ℝ => cexp ((u * v : ℝ) * I) *
        cexp (((s * Real.sqrt v : ℝ) : ℂ) * (z : ℂ) * I) := by
      funext z; simp only [g]; rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e, integral_const_mul, ← charFun_apply_real, charFun_gaussianReal]
    congr 1
    rw [Complex.ofReal_exp]
    push_cast; ring_nf
  rw [h1, integral_prod g hgint]
  simp_rw [hinner]
  rw [integral_map hVm.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [h.V_nonneg] with ω hω
  have : 0 ≤ V ω := hω
  rw [Real.sq_sqrt this]

/-- **Question 8** (lines 347–349): `(M_n/a_n, V_n) → (√V Z, V)` in law, where `Z ∼ N(0,1)` is
independent of `V` (the limit pair being realized on any probability space `(Ω', P')` by `V'`
with the law of `V` and `Z' ∼ N(0,1)` independent of `V'`). -/
theorem q8_joint_law (h : Setting P ℱ M a V) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (V' Z' : Ω' → ℝ) (hV' : Measurable V')
    (hZ' : Measurable Z') (hlawV : P'.map V' = P.map V) (hlawZ : P'.map Z' = gaussianReal 0 1)
    (hind : IndepFun V' Z' P') :
    TendstoInDistribution (fun n ω => (M n ω / a n, normBracket P ℱ M a n ω)) atTop
      (fun ω' => (Real.sqrt (V' ω') * Z' ω', V' ω')) (fun _ => P) P' := by
  set T : ℝ × ℝ → WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
  have hT : Continuous T := WithLp.prod_continuous_toLp 2 ℝ ℝ
  have hX : ∀ n, Measurable (fun ω => (M n ω / a n, normBracket P ℱ M a n ω)) := fun n =>
    ((h.measurable_M n).div_const _).prodMk (measurable_normBracket P ℱ M a n)
  have hL : Measurable (fun ω' => (Real.sqrt (V' ω') * Z' ω', V' ω')) :=
    ((Real.continuous_sqrt.measurable.comp hV').mul hZ').prodMk hV'
  have key : TendstoInDistribution (fun n ω => T (M n ω / a n, normBracket P ℱ M a n ω)) atTop
      (fun ω' => T (Real.sqrt (V' ω') * Z' ω', V' ω')) (fun _ => P) P' := by
    apply TendstoInDistribution.of_tendsto_charFun
    · intro n; exact (hT.measurable.comp (hX n)).aemeasurable
    · exact (hT.measurable.comp hL).aemeasurable
    · intro w
      set s := (WithLp.ofLp w).1
      set u := (WithLp.ofLp w).2
      have hlhs : ∀ n, charFun (P.map (fun ω => T (M n ω / a n, normBracket P ℱ M a n ω))) w =
          ∫ ω, cexp (((s * (M n ω / a n) + u * normBracket P ℱ M a n ω : ℝ)) * I) ∂P := by
        intro n
        have hm : Measurable (fun ω => T (M n ω / a n, normBracket P ℱ M a n ω)) :=
          hT.measurable.comp (hX n)
        rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
        congr 1
      have hrhs : charFun (P'.map (fun ω' => T (Real.sqrt (V' ω') * Z' ω', V' ω'))) w =
          ∫ ω', cexp (((s * (Real.sqrt (V' ω') * Z' ω') + u * V' ω' : ℝ)) * I) ∂P' := by
        have hm : Measurable (fun ω' => T (Real.sqrt (V' ω') * Z' ω', V' ω')) :=
          hT.measurable.comp hL
        rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
        congr 1
      rw [funext hlhs, hrhs, limit_integral h V' Z' hV' hZ' hlawV hlawZ hind s u]
      exact q8_charFun_tendsto h s u
  have := key.continuous_comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)
  simpa [Function.comp_def, T] using this

/-- Non-vacuity of question 8: a limit pair `(V', Z')` exists (product of the law of `V` and
`N(0,1)`). -/
theorem q8_limit_exists (h : Setting P ℱ M a V) :
    ∃ (V' Z' : ℝ × ℝ → ℝ), Measurable V' ∧ Measurable Z' ∧
      ((P.map V).prod (gaussianReal 0 1)).map V' = P.map V ∧
      ((P.map V).prod (gaussianReal 0 1)).map Z' = gaussianReal 0 1 ∧
      IndepFun V' Z' ((P.map V).prod (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable_V.aemeasurable).mpr inferInstance
  refine ⟨Prod.fst, Prod.snd, measurable_fst, measurable_snd, by simp, by simp, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

/-- `V_n → V` in probability with `V > 0` a.s. gives `P(V_n ≤ 0) → 0`. -/
theorem prob_normBracket_nonpos_tendsto (h : Setting P ℱ M a V) (hVpos : ∀ᵐ ω ∂P, 0 < V ω) :
    Tendsto (fun n => P.real {ω | normBracket P ℱ M a n ω ≤ 0}) atTop (𝓝 0) := by
  have hVm := h.measurable_V
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set sV : ℕ → Set Ω := fun m => {ω | V ω ≤ 1 / ((m : ℝ) + 1)}
  have hsm : ∀ m, NullMeasurableSet (sV m) P := fun m =>
    (measurableSet_le hVm measurable_const).nullMeasurableSet
  have hanti : Antitone sV := by
    intro i j hij ω hω
    simp only [sV, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans ?_
    gcongr
  have hinter : P (⋂ m, sV m) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hVpos)
    simp only [sV, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    intro hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact absurd (hω m) (not_le.mpr hm)
  have ht := tendsto_measure_iInter_atTop hsm hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at ht
  have ht' : Tendsto (fun m => P.real (sV m)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa [Function.comp_def, measureReal_def] using this
  obtain ⟨m, hm⟩ := (ht'.eventually (gt_mem_nhds (half_pos hδ))).exists
  set γ := 1 / ((m : ℝ) + 1)
  have hγ : 0 < γ := by positivity
  have hV := h.hV
  rw [tendstoInMeasure_iff_measureReal_dist] at hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hV γ hγ).eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc P.real {ω | normBracket P ℱ M a n ω ≤ 0}
      ≤ P.real (sV m ∪ {ω | γ ≤ dist (normBracket P ℱ M a n ω) (V ω)}) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [sV, Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
        by_contra hcon
        push Not at hcon
        have := neg_abs_le (normBracket P ℱ M a n ω - V ω)
        simp only [γ] at hcon
        linarith [hcon.1, hcon.2]
    _ ≤ _ := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hm (hN n hn)
    _ = δ := by ring

/-- **Question 9** (lines 351–353): if `V > 0` a.s., then `M_n / √⟨M⟩_n → N(0,1)` in law, with
an arbitrary (measurable) convention `conv n` on `{V_n = 0}`. -/
theorem q9_self_normalized (h : Setting P ℱ M a V) (hVpos : ∀ᵐ ω ∂P, 0 < V ω)
    (conv : ℕ → Ω → ℝ) (hconv : ∀ n, Measurable (conv n)) :
    TendstoInDistribution
      (fun n ω => if normBracket P ℱ M a n ω = 0 then conv n ω
        else M n ω / Real.sqrt (bracket P ℱ M n ω)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hVm := h.measurable_V
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).mpr inferInstance
  set μ' := (P.map V).prod (gaussianReal 0 1)
  have hind : IndepFun Prod.fst Prod.snd μ' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [μ']
  have hQ8 := q8_joint_law h (P' := μ') Prod.fst Prod.snd measurable_fst measurable_snd
    (by simp [μ']) (by simp [μ']) hind
  set f : ℝ × ℝ → ℝ := fun p => if 0 < p.2 then p.1 / Real.sqrt p.2 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_fst.div (Real.continuous_sqrt.measurable.comp measurable_snd)) measurable_const
  have hfc : ∀ q : ℝ × ℝ, 0 < q.2 → ContinuousAt f q := by
    intro q hq
    have hg : ContinuousAt (fun p : ℝ × ℝ => p.1 / Real.sqrt p.2) q :=
      continuousAt_fst.div (Real.continuous_sqrt.continuousAt.comp continuousAt_snd)
        (Real.sqrt_pos.mpr hq).ne'
    refine hg.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show q ∈ {p : ℝ × ℝ | (0 : ℝ) < p.2} from hq)] with p hp
    simp only [f] at hp ⊢
    rw [ite_eq_left hp]
  have hpos' : ∀ᵐ p ∂μ', 0 < p.1 := by
    have h1 : ∀ᵐ v ∂(P.map V), 0 < v :=
      (ae_map_iff hVm.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr hVpos
    have h2 : μ'.map Prod.fst = P.map V := by simp [μ']
    rw [← h2] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hc : ∀ᵐ p ∂μ', ContinuousAt f (Real.sqrt p.1 * p.2, p.1) := by
    filter_upwards [hpos'] with p hp
    exact hfc _ hp
  have hcomp := ProSto.Basics.stableLevy_tendstoInDistribution_ae_continuous_comp
    (fun _ => P) μ' (fun n ω => (M n ω / a n, normBracket P ℱ M a n ω))
    (fun p => (Real.sqrt p.1 * p.2, p.1)) hQ8 f hf hc
  have hfL : (f ∘ fun p : ℝ × ℝ => (Real.sqrt p.1 * p.2, p.1)) =ᵐ[μ'] Prod.snd := by
    filter_upwards [hpos'] with p hp
    simp only [Function.comp_apply, f, ite_eq_left hp]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hlaw : μ'.map (f ∘ fun p : ℝ × ℝ => (Real.sqrt p.1 * p.2, p.1)) =
      (gaussianReal 0 1).map id := by
    rw [Measure.map_congr hfL, Measure.map_id]
    simp [μ']
  have hlim := ProSto.Basics.tendstoInDistribution_of_limit_law hcomp
    measurable_id.aemeasurable hlaw
  have hSm : ∀ n, Measurable (fun ω => if normBracket P ℱ M a n ω = 0 then conv n ω
      else M n ω / Real.sqrt (bracket P ℱ M n ω)) := by
    intro n
    have hb : Measurable (bracket P ℱ M n) :=
      Finset.measurable_sum _ fun k _ => measurable_condVar P ℱ M k
    exact Measurable.ite (measurableSet_eq_fun (measurable_normBracket P ℱ M a n)
      measurable_const) (hconv n)
      ((h.measurable_M n).div (Real.continuous_sqrt.measurable.comp hb))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hlim ?_ (fun n => (hSm n).aemeasurable)
  rw [tim_zero_iff]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
    (prob_normBracket_nonpos_tendsto h hVpos)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Function.comp_apply, f] at hω ⊢
  by_contra hcon
  push Not at hcon
  have ha := h.a_pos n hn
  have hne : normBracket P ℱ M a n ω ≠ 0 := hcon.ne'
  rw [ite_eq_right hne, ite_eq_left hcon] at hω
  have hb : 0 < bracket P ℱ M n ω := by
    have := hcon; simp only [normBracket] at this
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have hsq : Real.sqrt (normBracket P ℱ M a n ω) = Real.sqrt (bracket P ℱ M n ω) / a n := by
    rw [normBracket, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ha.le]
  rw [hsq] at hω
  have hsb : 0 < Real.sqrt (bracket P ℱ M n ω) := Real.sqrt_pos.mpr hb
  have : M n ω / Real.sqrt (bracket P ℱ M n ω) -
      M n ω / a n / (Real.sqrt (bracket P ℱ M n ω) / a n) = 0 := by
    field_simp; ring
  rw [this, norm_zero] at hω
  linarith

end Questions

end ProSto.Exams.P2627Ex5
