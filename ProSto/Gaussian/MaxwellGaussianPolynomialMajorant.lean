import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Global majorants for polynomial times a Gaussian

Source: `ch-gaussiennes.tex:431–433`. Each derivative of the Gaussian kernel
has a polynomial factor times the same Gaussian. This lemma supplies the
uniform scalar bound needed to integrate any fixed polynomial order against a
finite input measure; the identification of the derivative tensors with such
polynomials is a separate step.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace ProSto.Gaussian

/-- Every fixed polynomial power times the radial Gaussian is globally
bounded on the nonnegative half-line. -/
theorem maxwell_polynomial_gaussian_bounded (n : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ n * Real.exp (-r ^ 2 / 2) ≤ C := by
  let f : ℝ → ℝ := fun r => r ^ n * Real.exp (-r ^ 2 / 2)
  have hfcont : Continuous f := by
    change Continuous (fun r => r ^ n * Real.exp (-r ^ 2 / 2))
    fun_prop
  have hlin : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * r) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0)
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hsmall : Tendsto f atTop (𝓝 0) := by
    have hLittle := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (by norm_num : (0 : ℝ) < 1 / 2) (n : ℝ)
    have h := hLittle.tendsto_zero_of_tendsto hexp
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simp only [f]
    rw [Real.rpow_natCast]
    congr 1
    ring_nf
  have hEventually : ∀ᶠ r : ℝ in atTop, |f r| < 1 := by
    filter_upwards [hsmall.eventually (isOpen_Ioo.mem_nhds (by norm_num : (0:ℝ) ∈ Ioo (-1) 1))]
      with r hr
    exact abs_lt.mpr hr
  obtain ⟨R, hR⟩ := (eventually_atTop.1 hEventually)
  let K : Set ℝ := f '' Icc (0 : ℝ) (max R 0)
  have hK : BddAbove K := by
    exact (isCompact_Icc.image hfcont).bddAbove
  refine ⟨max (sSup K) 1, fun r hr => ?_⟩
  by_cases hrR : r ≤ max R 0
  · have hrK : f r ∈ K := by
      exact ⟨r, ⟨hr, hrR⟩, rfl⟩
    exact (le_max_of_le_left (le_csSup hK hrK))
  · have hRr : R ≤ r := le_trans (le_max_left _ _) (le_of_not_ge hrR)
    have hfr := hR r hRr
    have hpos : 0 ≤ f r := by
      dsimp [f]
      positivity
    have : f r ≤ 1 := le_of_lt (abs_lt.mp hfr).2
    exact le_trans this (le_max_right _ _)

/-- On a finite measure space, a polynomial times the radial Gaussian remains
integrable after any measurable finite-dimensional shift. The preceding scalar
bound supplies the constant majorant; the derivative formula itself is kept
separate. -/
theorem maxwell_shifted_polynomial_gaussian_integrable
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (h : α → E) (hh : Measurable h) (x : E) (n : ℕ) :
    Integrable (fun a => ‖x - h a‖ ^ n * Real.exp (-‖x - h a‖ ^ 2 / 2)) μ := by
  obtain ⟨C, hC⟩ := maxwell_polynomial_gaussian_bounded n
  have hCpos : 0 ≤ C := by
    have h1 : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ C := by
      simpa using hC 1 (by norm_num)
    have hp : 0 < Real.exp (-(1 : ℝ) ^ 2 / 2) := Real.exp_pos _
    exact le_trans (le_of_lt hp) h1
  have hmeas : AEStronglyMeasurable
      (fun a => ‖x - h a‖ ^ n * Real.exp (-‖x - h a‖ ^ 2 / 2)) μ := by
    have hm : Measurable (fun z : E => ‖x - z‖ ^ n * Real.exp (-‖x - z‖ ^ 2 / 2)) :=
      (by fun_prop : Continuous
        (fun z : E => ‖x - z‖ ^ n * Real.exp (-‖x - z‖ ^ 2 / 2))).measurable
    exact (hm.comp hh).aestronglyMeasurable
  apply (integrable_const C).mono' hmeas
  filter_upwards [] with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hC ‖x - h a‖ (norm_nonneg _)

/-- A polynomial-growth envelope of any fixed degree is also dominated by a
constant after multiplication by the radial Gaussian. -/
theorem maxwell_one_add_polynomial_gaussian_bounded (n : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ n * Real.exp (-r ^ 2 / 2) ≤ C := by
  obtain ⟨Cₙ, hCₙ⟩ := maxwell_polynomial_gaussian_bounded n
  have hCₙpos : 0 ≤ Cₙ := by
    have h1 : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ Cₙ := by
      simpa using hCₙ 1 (by norm_num)
    exact le_trans (le_of_lt (Real.exp_pos _)) h1
  refine ⟨max (2 ^ n : ℝ) (2 ^ n * Cₙ), fun r hr => ?_⟩
  have hexp : Real.exp (-r ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  by_cases hr1 : r ≤ 1
  · have hpow : (1 + r) ^ n ≤ (2 : ℝ) ^ n := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    calc
      (1 + r) ^ n * Real.exp (-r ^ 2 / 2) ≤ (2 : ℝ) ^ n * 1 :=
        mul_le_mul hpow hexp (by positivity) (by positivity)
      _ = (2 : ℝ) ^ n := by ring
      _ ≤ max (2 ^ n : ℝ) (2 ^ n * Cₙ) := le_max_left _ _
  · have hr1' : 1 ≤ r := le_of_not_ge hr1
    have hpow : (1 + r) ^ n ≤ (2 * r) ^ n := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    calc
      (1 + r) ^ n * Real.exp (-r ^ 2 / 2) ≤ (2 * r) ^ n * Real.exp (-r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ n * (r ^ n * Real.exp (-r ^ 2 / 2)) := by
        rw [mul_pow]
        ring
      _ ≤ 2 ^ n * Cₙ :=
        mul_le_mul_of_nonneg_left (hCₙ r hr) (by positivity)
      _ ≤ max (2 ^ n : ℝ) (2 ^ n * Cₙ) := le_max_right _ _

end ProSto.Gaussian
