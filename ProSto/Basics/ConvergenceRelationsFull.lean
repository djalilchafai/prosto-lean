import ProSto.Basics.ConvergenceRelationsAssembly
import ProSto.Basics.SlutskyLevyClosure

/-!
# The four independent arrows in the source convergence diagram

Source: `ch-rappels.tex:186–205,268–346`. The near/far estimate is applied
to the real and imaginary trigonometric tests. Lévy's criterion closes the
source's stated characteristic-function characterization, and the distribution
API yields all bounded continuous real test expectations. Hölder, Markov and
the tail-event proof remain the source proofs of the other three arrows.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace ProSto.Basics

/-- The source mean-order convergence uses the absolute-moment root. -/
def SourceMeanOrderConverges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ) (p : ℝ) : Prop :=
  Tendsto (fun n => (∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ^ p ∂μ) ^ (1 / p))
    atTop (𝓝 0)

/-- Threshold formulation of convergence in probability used in the course. -/
def SourceProbabilityConverges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0)

private theorem nearFar_lipschitz_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : SourceProbabilityConverges μ Xn X)
    (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ)
    (hBound : ∀ x, |f x| ≤ 1)
    (hLip : ∀ x y, |f x - f y| ≤ |t| * |x - y|) :
    Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop (𝓝 (∫ ω, f (X ω) ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hUniform : ∀ η > 0, ∃ δ > 0, ∀ x y,
      |x-y| ≤ δ → |f x-f y| ≤ η := by
    intro η hη
    refine ⟨η / (|t| + 1), by positivity, ?_⟩
    intro x y hxy
    calc
      |f x-f y| ≤ |t| * |x-y| := hLip x y
      _ ≤ |t| * (η / (|t|+1)) := mul_le_mul_of_nonneg_left hxy (abs_nonneg t)
      _ ≤ η := by
        have hden : 0 < |t| + 1 := by positivity
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hden).mpr (by nlinarith [abs_nonneg t])
  simpa only [Real.norm_eq_abs] using
    probability_implies_test_expectation_tendsto μ Xn X hXn hX f hf 1 hBound hUniform hProb

private theorem real_charFun_parts
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ) :
    charFun (μ.map Y) t =
      (∫ ω, Real.cos (t * Y ω) ∂μ : ℝ) +
      (∫ ω, Real.sin (t * Y ω) ∂μ : ℝ) * Complex.I := by
  let F : Ω → ℂ := fun ω => Complex.exp ((t * Y ω : ℝ) * Complex.I)
  have hInt : Integrable F μ := by
    apply (integrable_const (1 : ℝ)).mono' (by dsimp [F]; fun_prop)
    filter_upwards [] with ω
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I (t * Y ω))
  have hMap : charFun (μ.map Y) t = ∫ ω, F ω ∂μ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp [F, Complex.ofReal_mul]
  have hre : (∫ ω, F ω ∂μ).re = ∫ ω, Real.cos (t * Y ω) ∂μ := by
    calc
      (∫ ω, F ω ∂μ).re = ∫ ω, (F ω).re ∂μ := (integral_re hInt).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact Complex.exp_ofReal_mul_I_re (t * Y ω)
  have him : (∫ ω, F ω ∂μ).im = ∫ ω, Real.sin (t * Y ω) ∂μ := by
    calc
      (∫ ω, F ω ∂μ).im = ∫ ω, (F ω).im ∂μ := (integral_im hInt).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact Complex.exp_ofReal_mul_I_im (t * Y ω)
  rw [hMap, ← Complex.re_add_im (∫ ω, F ω ∂μ), hre, him]

/-- Probability convergence implies actual distribution convergence, closed
from the source near/far argument applied to trigonometric tests. -/
theorem sourceProbability_implies_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : SourceProbabilityConverges μ Xn X) :
    TendstoInDistribution Xn atTop X (fun _ => μ) μ := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hXn n).aemeasurable) hX.aemeasurable
  intro t
  have hcos := nearFar_lipschitz_test_limit μ Xn X hXn hX hProb
    (fun x => Real.cos (t*x)) (by fun_prop) t
    (fun x => abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    (fun x y => (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← mul_sub, abs_mul]))
  have hsin := nearFar_lipschitz_test_limit μ Xn X hXn hX hProb
    (fun x => Real.sin (t*x)) (by fun_prop) t
    (fun x => abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    (fun x y => (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← mul_sub, abs_mul]))
  have h := ((Complex.continuous_ofReal.tendsto _).comp hcos).add
    (((Complex.continuous_ofReal.tendsto _).comp hsin).mul_const Complex.I)
  simpa only [Function.comp_apply, ← real_charFun_parts μ _ (hXn _) t, ← real_charFun_parts μ X hX t] using h

/-- Exact source definition of law convergence: every bounded continuous real
function has convergent expectations. No uniform continuity is assumed here. -/
theorem sourceProbability_implies_all_bounded_continuous_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : SourceProbabilityConverges μ Xn X)
    (f : ℝ → ℝ) (hf : Continuous f) (hBound : ∃ B, ∀ x, |f x| ≤ B) :
    Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop (𝓝 (∫ ω, f (X ω) ∂μ)) := by
  obtain ⟨B, hB⟩ := hBound
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf B
    (fun x => by simpa only [Real.norm_eq_abs] using hB x)
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hXn n).aemeasurable) hX.aemeasurable).mp
      (sourceProbability_implies_tendstoInDistribution μ Xn X hXn hX hProb) F

/-- The four implications hold independently, with their own antecedents. -/
theorem convergence_relations_independent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (SourceMeanOrderConverges μ Xn X q → SourceMeanOrderConverges μ Xn X p) ∧
    (SourceMeanOrderConverges μ Xn X p → SourceProbabilityConverges μ Xn X) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))) →
      SourceProbabilityConverges μ Xn X) ∧
    (SourceProbabilityConverges μ Xn X →
      TendstoInDistribution Xn atTop X (fun _ => μ) μ) := by
  refine ⟨?_, ?_, ?_, sourceProbability_implies_tendstoInDistribution μ Xn X hXn hX⟩
  · intro h
    exact real_moment_order_tendsto_zero μ (fun n ω => Xn n ω-X ω)
      (fun n => (hXn n).sub hX) hp hpq h
  · intro h
    exact real_Lq_convergence_implies_probability μ (fun n ω => Xn n ω-X ω)
      (fun n => (hXn n).sub hX) hp (le_refl p) h
  · intro h
    apply almostSure_convergence_implies_probability μ (fun n ω => Xn n ω-X ω)
      (fun n => (hXn n).sub hX)
    filter_upwards [h] with ω hω
    simpa using hω.sub_const (X ω)

end ProSto.Basics
