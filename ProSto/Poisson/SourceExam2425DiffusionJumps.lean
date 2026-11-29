import ProSto.Poisson.InsuranceCompoundPoissonConditionalCharacteristic
import ProSto.Poisson.PoissonBusParadoxCountVariance
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonInverseClockLimit
import ProSto.Brownian.MBSLLNFullSourceTheorem
import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.BrownianSourceScalarExistence
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal BigOperators
/-!
# Examen 2024-2025, exercice « Diffusion et sauts », modèle et questions 1–2

Source: examen-prosto-2024-2025.tex:111-126 (model, questions 1-2) and
477-512 (solution). `N` is the PPS(0,λ) of the course (counting process of
iid `Exp(λ)` waits, ch-poisson.tex:322-328); the marks `Z_n` (indexed from
zero) are iid of law `μ`; `B` is a real Brownian motion with measurable
coordinates; the three ingredients are mutually independent, expressed as
`N ⊥ Z` and `(N,Z) ⊥ B` on the original space.
-/

noncomputable section
namespace ProSto.Poisson

/-- Original model of examen-prosto-2024-2025.tex:114-121. -/
structure Exam2425DiffusionJumpModel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E Z : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (rate : ℝ) (μ : Measure ℝ) : Prop where
  wait_measurable : ∀ n, Measurable (E n)
  rate_pos : 0 < rate
  wait_law : ∀ n, HasLaw (E n) (expMeasure rate) P
  wait_independent : iIndepFun E P
  mark_measurable : ∀ n, Measurable (Z n)
  mark_law : ∀ n, HasLaw (Z n) μ P
  mark_independent : iIndepFun Z P
  brownian : IsBrownianReal B P
  brownian_measurable : ∀ t, Measurable (B t)
  count_marks_independent :
    IndepFun (fun ω => sourcePoissonPath (fun n => E n ω)) (fun ω n => Z n ω) P
  jumps_brownian_independent :
    IndepFun (fun ω => (sourcePoissonPath (fun n => E n ω), fun n => Z n ω))
      (fun ω t => B t ω) P

/-- `X_t = B_t + ∑_{1 ≤ n ≤ N_t} Z_n` (marks indexed from zero). -/
def exam2425Process {Ω : Type*} (E Z : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω + insuranceCompoundPoissonSum E Z t ω

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E Z : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {rate : ℝ} {μ : Measure ℝ}

namespace Exam2425DiffusionJumpModel

theorem mark_identDistrib (h : Exam2425DiffusionJumpModel P E Z B rate μ) (n : ℕ) :
    IdentDistrib (Z n) (Z 0) P P :=
  ⟨(h.mark_measurable n).aemeasurable, (h.mark_measurable 0).aemeasurable,
    (h.mark_law n).map_eq.trans (h.mark_law 0).map_eq.symm⟩

theorem law_isProbability (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    IsProbabilityMeasure μ := by
  rw [← (h.mark_law 0).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff (h.mark_measurable 0).aemeasurable).2 inferInstance

theorem count_measurable (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ) :
    Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) :=
  (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr h.wait_measurable)

theorem compound_measurable (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    Measurable (insuranceCompoundPoissonSum E Z t) :=
  insuranceCompoundPoissonSum_measurable E Z h.wait_measurable h.mark_measurable t

theorem process_measurable (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    Measurable (exam2425Process E Z B t) :=
  (h.brownian_measurable t).add (h.compound_measurable t)

theorem count_law (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩) P :=
  sourcePoisson_count_has_poisson_law P E h.wait_measurable rate h.rate_pos
    h.wait_law h.wait_independent t t.prop

theorem count_indep_marks (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    IndepFun (fun ω => sourcePoissonCount (fun i => E i ω) t) (fun ω i => Z i ω) P :=
  h.count_marks_independent.comp (measurable_pi_apply t) measurable_id

theorem compound_indep_brownian (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    IndepFun (B t) (insuranceCompoundPoissonSum E Z t) P := by
  let F : (ℝ≥0 → ℕ) × (ℕ → ℝ) → ℝ := fun p => insuranceCompoundRandomSum (p.1 t, p.2)
  have hF : Measurable F :=
    insuranceCompoundRandomSum_measurable.comp
      (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)
  have hi := h.jumps_brownian_independent.comp hF (measurable_pi_apply t)
  exact hi.symm

/-- Question 1 / solution 482-497: the characteristic function of `X_t`. -/
theorem process_charFun (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) (θ : ℝ) :
    charFun (P.map (exam2425Process E Z B t)) θ =
      Complex.exp (-(t : ℂ) * ((θ : ℂ)^2 / 2 + (rate : ℂ) * (1 - charFun μ θ))) := by
  have hmul := (h.compound_indep_brownian t).charFun_map_fun_add_eq_mul
    (h.brownian_measurable t).aemeasurable (h.compound_measurable t).aemeasurable
  have hX : P.map (exam2425Process E Z B t) =
      P.map (fun ω => B t ω + insuranceCompoundPoissonSum E Z t ω) := rfl
  rw [hX, hmul, Pi.mul_apply, (h.brownian.hasLaw_eval t).map_eq, charFun_gaussianReal]
  have hc := insuranceCompoundPoisson_charFun P _ (h.count_measurable t)
    ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩ (h.count_law t) Z h.mark_measurable
    h.mark_independent h.mark_identDistrib (h.count_indep_marks t) θ
  have hS : P.map (insuranceCompoundPoissonSum E Z t) =
      P.map (fun ω => ∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), Z i ω) := rfl
  have hc' : charFun (P.map (insuranceCompoundPoissonSum E Z t)) θ =
      Complex.exp (((rate : ℂ) * (t : ℂ)) * (charFun μ θ - 1)) := by
    rw [hS, hc, (h.mark_law 0).map_eq]
    congr 2
    change (((rate * (t : ℝ) : ℝ)) : ℂ) = _
    push_cast; ring
  rw [hc', ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Gaussian marginal: `B_t ∼ N(0,t)` and `φ_{B_t}(θ) = φ_{N(0,1)}(√t θ) = e^{-tθ²/2}`. -/
theorem brownian_charFun (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) (θ : ℝ) :
    (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) ∧
      charFun (gaussianReal 0 1) (Real.sqrt t * θ) =
        Complex.exp (-(t : ℂ) * (θ : ℂ)^2 / 2) := by
  have hlaw := h.brownian.hasLaw_eval t
  have h1 : (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) =
      Complex.exp (-(t : ℂ) * (θ : ℂ)^2 / 2) := by
    have he := hlaw.integral_comp (f := fun x : ℝ => Complex.exp ((x : ℂ) * θ * I))
      (by fun_prop)
    simp only [Function.comp_def] at he
    rw [he]
    have hc := charFun_gaussianReal (μ := 0) (v := t) θ
    rw [charFun_apply_real] at hc
    have hc' : (∫ x, Complex.exp ((x : ℂ) * θ * I) ∂gaussianReal 0 t) =
        ∫ x, Complex.exp ((θ : ℂ) * x * I) ∂gaussianReal 0 t := by
      congr 1; funext x; ring_nf
    rw [hc', hc]
    congr 1
    push_cast; ring
  have h2 : charFun (gaussianReal 0 1) (Real.sqrt t * θ) =
      Complex.exp (-(t : ℂ) * (θ : ℂ)^2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    have hs : ((Real.sqrt t : ℝ) : ℂ)^2 = (t : ℂ) := by
      rw [← Complex.ofReal_pow]; exact congrArg Complex.ofReal (Real.sq_sqrt t.prop)
    push_cast
    rw [mul_pow, hs]
    ring
  exact ⟨h1.trans h2.symm, h2⟩

/-- Solution 482-492: the printed chain of equalities, with the actual
conditional expectation given `σ(N_t)`. -/
theorem process_charFun_chain (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (t : ℝ≥0) (θ : ℝ) :
    charFun (P.map (exam2425Process E Z B t)) θ =
        ∫ ω, Complex.exp ((exam2425Process E Z B t ω : ℂ) * θ * I) ∂P ∧
      (∫ ω, Complex.exp ((exam2425Process E Z B t ω : ℂ) * θ * I) ∂P) =
        (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) *
          ∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P ∧
      (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) *
          ∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          ∫ ω, charFun μ θ ^ (sourcePoissonCount (fun i => E i ω) t) ∂P ∧
      charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          ∫ ω, charFun μ θ ^ (sourcePoissonCount (fun i => E i ω) t) ∂P =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          Complex.exp (-(rate * t : ℂ) + (rate * t : ℂ) * charFun μ θ) := by
  set N : Ω → ℕ := fun ω => sourcePoissonCount (fun i => E i ω) t with hNdef
  have hN : Measurable N := h.count_measurable t
  have hmS := h.compound_measurable t
  have hmB := h.brownian_measurable t
  let g : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * θ * I)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hcond := insuranceRandomSum_conditional_characteristic P N hN Z h.mark_measurable
    h.mark_independent h.mark_identDistrib (h.count_indep_marks t) θ
  have hcondInt : (∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
      MeasurableSpace.comap N inferInstance]) ω ∂P) =
      ∫ ω, Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I) ∂P :=
    integral_condExp hN.comap_le
  have hpow : (∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
      MeasurableSpace.comap N inferInstance]) ω ∂P) = ∫ ω, charFun μ θ ^ N ω ∂P := by
    rw [← (h.mark_law 0).map_eq]
    exact integral_congr_ae hcond
  have hindep : IndepFun (fun ω => g (B t ω)) (fun ω => g (insuranceCompoundPoissonSum E Z t ω)) P :=
    (h.compound_indep_brownian t).comp hg hg
  have hfac : (∫ ω, Complex.exp ((exam2425Process E Z B t ω : ℂ) * θ * I) ∂P) =
      (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) *
        ∫ ω, Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I) ∂P := by
    have hm := hindep.integral_mul_eq_mul_integral
      (hg.comp hmB).aestronglyMeasurable (hg.comp hmS).aestronglyMeasurable
    simp only [Pi.mul_apply, g] at hm
    rw [← hm]
    congr 1; funext ω
    simp only [exam2425Process]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpoisson := insurancePoissonPower_expectation P N _ (h.count_law t) (charFun μ θ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charFun_apply_real, integral_map (h.process_measurable t).aemeasurable (by fun_prop)]
    congr 1; funext ω; ring_nf
  · rw [hfac, hcondInt]
  · rw [(h.brownian_charFun t θ).1, hpow]
  · congr 1
    rw [hpoisson]
    congr 1
    change -(((rate * (t : ℝ) : ℝ)) : ℂ) + (((rate * (t : ℝ) : ℝ)) : ℂ) * charFun μ θ = _
    push_cast; ring

/-- Solution 493-497: `φ_{N(0,1)}(θ) = e^{-θ²/2}` and the final formula. -/
theorem process_charFun_final (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    (∀ θ : ℝ, charFun (gaussianReal 0 1) θ = Complex.exp (-(θ : ℂ)^2 / 2)) ∧
    ∀ θ : ℝ, charFun (P.map (exam2425Process E Z B t)) θ =
      Complex.exp (-(t : ℂ) * ((θ : ℂ)^2 / 2 + (rate : ℂ) * (1 - charFun μ θ))) := by
  refine ⟨fun θ => ?_, h.process_charFun t⟩
  rw [charFun_gaussianReal]; congr 1; push_cast; ring

/-- The ingredients of the long-time strong law (solution 503-510). -/
theorem longTime_ingredients (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ : Integrable (fun x : ℝ => x) μ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop ∧
      (∀ᶠ t : ℝ≥0 in atTop, 0 < sourcePoissonCount (fun i => E i ω) t) ∧
      Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ))
        atTop (𝓝 rate) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) atTop
        (𝓝 (∫ x, x ∂μ)) ∧
      (∀ t : ℝ≥0, 0 < sourcePoissonCount (fun i => E i ω) t →
        exam2425Process E Z B t ω / (t : ℝ) =
          B t ω / (t : ℝ) + ((sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ)) *
            ((∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), Z i ω) /
              (sourcePoissonCount (fun i => E i ω) t : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / (t : ℝ)) atTop
        (𝓝 (0 + rate * ∫ x, x ∂μ)) := by
  have hInt : Integrable (Z 0) P := (h.mark_law 0).integrable hμ
  have hmean : (∫ ω, Z 0 ω ∂P) = ∫ x, x ∂μ := (h.mark_law 0).integral_eq
  filter_upwards [(ProSto.Martingales.iidStrongLaw_reverse_source Z h.mark_measurable
      h.mark_independent h.mark_identDistrib hInt).1,
    sourcePoisson_count_strongLaw P E h.wait_measurable rate h.rate_pos h.wait_law
      h.wait_independent,
    sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent,
    (ProSto.Brownian.MBSLLN_full_source_theorem h.brownian).1] with ω hZ hNlim hGood hB
  have hN : Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop :=
    sourcePoissonCount_tendsto_atTop _ hGood.1 hGood.2
  rw [hmean] at hZ
  have hid : ∀ t : ℝ≥0, 0 < sourcePoissonCount (fun i => E i ω) t →
      exam2425Process E Z B t ω / (t : ℝ) =
        B t ω / (t : ℝ) + ((sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ)) *
          ((∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), Z i ω) /
            (sourcePoissonCount (fun i => E i ω) t : ℝ)) := by
    intro t ht
    have hne : (sourcePoissonCount (fun i => E i ω) t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
    simp only [exam2425Process, insuranceCompoundPoissonSum, add_div]
    congr 1
    rw [div_mul_div_comm, mul_comm (sourcePoissonCount (fun i => E i ω) t : ℝ),
      mul_div_mul_right _ _ hne]
  refine ⟨hN, hN.eventually_gt_atTop 0, hB, hNlim, hZ, hid, ?_⟩
  have hprod := hB.add (hNlim.mul (hZ.comp hN))
  refine hprod.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with t ht
  exact (hid t ht).symm

/-- Question 2 / solution 511-512: `X_t/t → λm`, `X_t ∼ tλm`, and `X_t → ±∞`
according to the sign of `m ≠ 0`. -/
theorem longTime_behaviour (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ : Integrable (fun x : ℝ => x) μ) (m : ℝ) (hm : ∫ x, x ∂μ = m) (hm0 : m ≠ 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / (t : ℝ)) atTop (𝓝 (rate * m)) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / ((t : ℝ) * rate * m)) atTop (𝓝 1) ∧
      (0 < m → Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) atTop atTop) ∧
      (m < 0 → Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) atTop atBot) := by
  filter_upwards [h.longTime_ingredients hμ] with ω hω
  have hlim := hω.2.2.2.2.2.2
  rw [zero_add, hm] at hlim
  have hr := h.rate_pos
  have hrm : rate * m ≠ 0 := mul_ne_zero hr.ne' hm0
  have htR : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hX : ∀ᶠ t : ℝ≥0 in atTop, exam2425Process E Z B t ω =
      (t : ℝ) * (exam2425Process E Z B t ω / (t : ℝ)) := by
    filter_upwards [htR.eventually_gt_atTop 0] with t ht
    field_simp
  refine ⟨hlim, ?_, ?_, ?_⟩
  · have := hlim.div_const (rate * m)
    rw [div_self hrm] at this
    refine this.congr' ?_
    filter_upwards [htR.eventually_gt_atTop 0] with t ht
    field_simp
  · intro hpos
    have hrmpos : 0 < rate * m := mul_pos hr hpos
    exact (htR.atTop_mul_pos hrmpos hlim).congr' (hX.mono fun t ht => ht.symm)
  · intro hneg
    have hrmneg : rate * m < 0 := mul_neg_of_pos_of_neg hr hneg
    exact (htR.atTop_mul_neg hrmneg hlim).congr' (hX.mono fun t ht => ht.symm)

omit [IsProbabilityMeasure P] in
/-- `B_t ∼ N(0,1)` holds exactly at `t = 1`. -/
theorem _root_.ProSto.Poisson.exam2425_brownian_standard_iff
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    HasLaw (B t) (gaussianReal 0 1) P ↔ t = 1 := by
  constructor
  · intro h1
    have he : gaussianReal 0 1 = gaussianReal 0 t :=
      h1.map_eq.symm.trans (hB.hasLaw_eval t).map_eq
    have hv := congrArg (fun ν : Measure ℝ => Var[id; ν]) he
    simp only [variance_id_gaussianReal] at hv
    exact_mod_cast hv.symm
  · rintro rfl
    exact hB.hasLaw_eval 1

end Exam2425DiffusionJumpModel


/-! ### A genuine realization of the model (non-vacuity of the standing hypotheses) -/

namespace Exam2425Realization

abbrev Sample := ((ℕ → ℝ) × (ℕ → ℝ)) × ProSto.Brownian.PreBrownianNormalSample

variable (rate : ℝ) [hr : Fact (0 < rate)] (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hr.out

def waitRow : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => expMeasure rate)
def markRow : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ)
instance : IsProbabilityMeasure (waitRow rate) := by unfold waitRow; infer_instance
instance : IsProbabilityMeasure (markRow μ) := by unfold markRow; infer_instance

def law : Measure Sample :=
  ((waitRow rate).prod (markRow μ)).prod ProSto.Brownian.preBrownianNormalProduct
instance : IsProbabilityMeasure (law rate μ) := by unfold law; infer_instance

def waits (i : ℕ) (ω : Sample) : ℝ := ω.1.1 i
def marks (i : ℕ) (ω : Sample) : ℝ := ω.1.2 i
def motion (t : ℝ≥0) (ω : Sample) : ℝ := ProSto.Brownian.brownianSourceScalarModel t ω.2

theorem realization :
    Exam2425DiffusionJumpModel (law rate μ) waits marks motion rate μ := by
  have hfst : HasLaw (fun ω : Sample => ω.1) ((waitRow rate).prod (markRow μ)) (law rate μ) :=
    measurePreserving_fst.hasLaw
  have hsnd : HasLaw (fun ω : Sample => ω.2) ProSto.Brownian.preBrownianNormalProduct
      (law rate μ) := measurePreserving_snd.hasLaw
  have hE : HasLaw (fun ω : Sample => ω.1.1) (waitRow rate) (law rate μ) :=
    (measurePreserving_fst.hasLaw).comp hfst
  have hZ : HasLaw (fun ω : Sample => ω.1.2) (markRow μ) (law rate μ) :=
    (measurePreserving_snd.hasLaw).comp hfst
  have hEl (i : ℕ) : HasLaw (waits i) (expMeasure rate) (law rate μ) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure rate) i).hasLaw.comp hE
  have hZl (i : ℕ) : HasLaw (marks i) μ (law rate μ) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw.comp hZ
  have hEm (i : ℕ) : Measurable (waits i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hZm (i : ℕ) : Measurable (marks i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hei : iIndepFun waits (law rate μ) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hEl hE.aemeasurable).mpr hE
  have hzi : iIndepFun marks (law rate μ) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hZl hZ.aemeasurable).mpr hZ
  have hEZ : IndepFun (fun ω : Sample => ω.1.1) (fun ω : Sample => ω.1.2) (law rate μ) :=
    (indepFun_iff_hasLaw_prodMk_prod hE hZ).mpr hfst
  have hPB : IndepFun (fun ω : Sample => ω.1) (fun ω : Sample => ω.2) (law rate μ) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨by fun_prop, by simp [law]⟩
  have hBB := ProSto.Brownian.brownianSourceScalarModel_isBrownian
  have hBm (t : ℝ≥0) : Measurable (motion t) :=
    (ProSto.Brownian.brownianSourceScalarModel_measurable t).comp measurable_snd
  have hBrown : IsBrownianReal motion (law rate μ) :=
    { hasLaw := fun I => (hBB.hasLaw I).comp hsnd
      cont := (measurePreserving_snd (μ := (waitRow rate).prod (markRow μ))
          (ν := ProSto.Brownian.preBrownianNormalProduct)).quasiMeasurePreserving.ae hBB.cont }
  refine ⟨hEm, hr.out, hEl, hei, hZm, hZl, hzi, hBrown, hBm, ?_, ?_⟩
  · exact hEZ.comp measurable_sourcePoissonPath measurable_id
  · have hmeasB : Measurable (fun (x : ProSto.Brownian.PreBrownianNormalSample) (t : ℝ≥0) =>
        ProSto.Brownian.brownianSourceScalarModel t x) :=
      measurable_pi_iff.mpr ProSto.Brownian.brownianSourceScalarModel_measurable
    exact hPB.comp (measurable_sourcePoissonPath.prodMap measurable_id) hmeasB

end Exam2425Realization


/-! ### Source endpoints -/

/-- Model 111-121: the standing hypotheses are realized on a genuine product space
for every intensity `λ > 0` and every law `μ` (non-vacuity). -/
theorem source_exam2425_diffusion_model_realization
    (rate : ℝ) [Fact (0 < rate)] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Exam2425DiffusionJumpModel (Exam2425Realization.law rate μ) Exam2425Realization.waits
      Exam2425Realization.marks Exam2425Realization.motion rate μ :=
  Exam2425Realization.realization rate μ

/-- Model 111-121: for every model, `X_t = B_t + ∑_{1≤n≤N_t} Z_n` is a real random
variable, `N_t ∼ Poi(λt)`, `B_t ∼ N(0,t)`, `μ` is a probability law. -/
theorem source_exam2425_diffusion_process
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) :
    IsProbabilityMeasure μ ∧
    (∀ t : ℝ≥0, Measurable (exam2425Process E Z B t)) ∧
    (∀ t : ℝ≥0, ∀ ω, exam2425Process E Z B t ω =
      B t ω + ∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), Z i ω) ∧
    (∀ t : ℝ≥0, HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩) P) ∧
    (∀ t : ℝ≥0, HasLaw (B t) (gaussianReal 0 t) P) :=
  ⟨h.law_isProbability, h.process_measurable, fun _ _ => rfl, h.count_law,
    h.brownian.hasLaw_eval⟩

/-- Question 1 and solution 493-497: `φ_{X_t}(θ) = exp(-t(θ²/2 + λ(1-φ_μ(θ))))`. -/
theorem source_exam2425_diffusion_charFun
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    (∀ θ : ℝ, charFun (gaussianReal 0 1) θ = Complex.exp (-(θ : ℂ)^2 / 2)) ∧
    ∀ θ : ℝ, charFun (P.map (exam2425Process E Z B t)) θ =
      Complex.exp (-(t : ℂ) * ((θ : ℂ)^2 / 2 + (rate : ℂ) * (1 - charFun μ θ))) :=
  h.process_charFun_final t

/-- Solution 482-492: every equality of the printed chain. -/
theorem source_exam2425_diffusion_charFun_chain
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) (θ : ℝ) :
    (charFun (P.map (exam2425Process E Z B t)) θ =
        ∫ ω, Complex.exp ((exam2425Process E Z B t ω : ℂ) * θ * I) ∂P ∧
      (∫ ω, Complex.exp ((exam2425Process E Z B t ω : ℂ) * θ * I) ∂P) =
        (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) *
          ∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P ∧
      (∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) *
          ∫ ω, (P[(fun ω => Complex.exp ((insuranceCompoundPoissonSum E Z t ω : ℂ) * θ * I)) |
            MeasurableSpace.comap (fun ω => sourcePoissonCount (fun i => E i ω) t)
              inferInstance]) ω ∂P =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          ∫ ω, charFun μ θ ^ (sourcePoissonCount (fun i => E i ω) t) ∂P ∧
      charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          ∫ ω, charFun μ θ ^ (sourcePoissonCount (fun i => E i ω) t) ∂P =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) *
          Complex.exp (-(rate * t : ℂ) + (rate * t : ℂ) * charFun μ θ)) ∧
    ((∫ ω, Complex.exp ((B t ω : ℂ) * θ * I) ∂P) =
        charFun (gaussianReal 0 1) (Real.sqrt t * θ) ∧
      charFun (gaussianReal 0 1) (Real.sqrt t * θ) =
        Complex.exp (-(t : ℂ) * (θ : ℂ)^2 / 2)) :=
  ⟨h.process_charFun_chain t θ, h.brownian_charFun t θ⟩

/-- Solution 479-481, literal statement `B_t ∼ N(0,1)`: FALSE except at `t = 1`.
For every model it holds iff `t = 1`; on the genuine realization it fails at `t = 0`. -/
theorem source_exam2425_diffusion_marginal_slip_counterexample :
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {E Z : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {rate : ℝ} {μ : Measure ℝ},
        Exam2425DiffusionJumpModel P E Z B rate μ →
        ∀ t : ℝ≥0, HasLaw (B t) (gaussianReal 0 1) P ↔ t = 1) ∧
    (haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
     Exam2425DiffusionJumpModel (Exam2425Realization.law 1 (Measure.dirac 0))
        Exam2425Realization.waits Exam2425Realization.marks Exam2425Realization.motion 1
        (Measure.dirac 0) ∧
      ¬ HasLaw (Exam2425Realization.motion 0) (gaussianReal 0 1)
        (Exam2425Realization.law 1 (Measure.dirac 0))) := by
  refine ⟨fun h t => exam2425_brownian_standard_iff h.brownian t, ?_⟩
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hm := Exam2425Realization.realization 1 (Measure.dirac (0 : ℝ))
  refine ⟨hm, fun hl => ?_⟩
  have := (exam2425_brownian_standard_iff hm.brownian 0).mp hl
  exact zero_ne_one this

/-- Corrected companion of solution 479-481: `B_t ∼ N(0,t)` and `N_t ∼ Poi(λt)`. -/
theorem source_exam2425_diffusion_marginals_corrected
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) (t : ℝ≥0) :
    HasLaw (B t) (gaussianReal 0 t) P ∧
    HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate * t, mul_nonneg h.rate_pos.le t.prop⟩) P :=
  ⟨h.brownian.hasLaw_eval t, h.count_law t⟩

/-- Solution 503-510: the three strong laws, `N_t → ∞`, `N_t > 0` eventually,
the printed decomposition and the limit `0 + λm` (the printed `λμ`). -/
theorem source_exam2425_diffusion_longTime_ingredients
    (h : Exam2425DiffusionJumpModel P E Z B rate μ) (hμ : Integrable (fun x : ℝ => x) μ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 => sourcePoissonCount (fun i => E i ω) t) atTop atTop ∧
      (∀ᶠ t : ℝ≥0 in atTop, 0 < sourcePoissonCount (fun i => E i ω) t) ∧
      Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ))
        atTop (𝓝 rate) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) atTop
        (𝓝 (∫ x, x ∂μ)) ∧
      (∀ t : ℝ≥0, 0 < sourcePoissonCount (fun i => E i ω) t →
        exam2425Process E Z B t ω / (t : ℝ) =
          B t ω / (t : ℝ) + ((sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ)) *
            ((∑ i ∈ Finset.range (sourcePoissonCount (fun i => E i ω) t), Z i ω) /
              (sourcePoissonCount (fun i => E i ω) t : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / (t : ℝ)) atTop
        (𝓝 (0 + rate * ∫ x, x ∂μ)) :=
  h.longTime_ingredients hμ

/-- Question 2 and solution 511-512: when `μ` has mean `m ≠ 0`, a.s.
`X_t/t → λm`, `X_t ∼ tλm`, and `X_t → +∞` if `m > 0`, `X_t → -∞` if `m < 0`. -/
theorem source_exam2425_diffusion_longTime
    (h : Exam2425DiffusionJumpModel P E Z B rate μ)
    (hμ : Integrable (fun x : ℝ => x) μ) (m : ℝ) (hm : ∫ x, x ∂μ = m) (hm0 : m ≠ 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / (t : ℝ)) atTop (𝓝 (rate * m)) ∧
      Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω / ((t : ℝ) * rate * m)) atTop (𝓝 1) ∧
      (0 < m → Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) atTop atTop) ∧
      (m < 0 → Tendsto (fun t : ℝ≥0 => exam2425Process E Z B t ω) atTop atBot) :=
  h.longTime_behaviour hμ m hm hm0

end ProSto.Poisson
