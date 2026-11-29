import Mathlib.Probability.BrownianMotion.Basic

/-!
# The multi-time dominated-convergence step in Blumenthal's zero-one proof

Source: `ch-brownien.tex`, proof of `bmprop` (i), lines 615–629. The source
replaces each `B tᵢ` by `B tᵢ - B ε`, uses independence of the shifted
multi-time vector from `F_ε` to factor the expectation on `A ∈ F₀₊`, then lets
`ε → 0⁺` by continuity and dominated convergence.

This module formalizes that limiting passage along any positive sequence
`εₙ → 0` lying below all listed times. The independence of the event indicator
and each shifted multi-time vector is an explicit interface: deriving it from
a particular filtration and the independent-increments theorem is the next
source step. No monotone-class or zero-one conclusion is included.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProSto.Brownian

/-- The source's finite-dimensional test-function identity, after taking the
limit `εₙ → 0⁺`.  The hypothesis `hFactor` is precisely the expectation
factorization supplied in the text by independence of the shifted vector
`(B(tᵢ) - B(εₙ))ᵢ` from `F_{εₙ}` and `A ∈ F₀₊`. -/
theorem bmprop_multiTime_test_integral_factorization_of_shifted_independence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {k : ℕ} (times : Fin k → ℝ≥0)
    (ε : ℕ → ℝ≥0)
    (hεTendsto : Filter.Tendsto (fun n => (ε n : ℝ)) Filter.atTop (𝓝 0))
    (hεPos : ∀ n, 0 < ε n)
    (hεLess : ∀ n i, ε n < times i)
    (A : Set Ω) (hA : MeasurableSet A)
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hfBound : ∀ x, ‖f x‖ ≤ C)
    (hIndependent : ∀ n, 0 < ε n → (∀ i, ε n < times i) →
      (A.indicator (fun _ : Ω => (1 : ℝ))) ⟂ᵢ[P]
        (fun ω => fun i => B (times i) ω - B (ε n) ω)) :
    ∫ ω in A, f (fun i => B (times i) ω) ∂P =
      (P A).toReal * ∫ ω, f (fun i => B (times i) ω) ∂P := by
  let hPre := hB.toIsPreBrownianReal
  haveI : IsProbabilityMeasure P := hPre.isGaussianProcess.isProbabilityMeasure
  let χA : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
  let X : ℕ → Ω → Fin k → ℝ := fun n ω i => B (times i) ω - B (ε n) ω
  let X₀ : Ω → Fin k → ℝ := fun ω i => B (times i) ω
  have hXMeas (n : ℕ) : AEMeasurable (X n) P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact (hPre.aemeasurable (times i)).sub (hPre.aemeasurable (ε n))
  have hX₀Meas : AEMeasurable X₀ P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact hPre.aemeasurable (times i)
  have hXfMeas (n : ℕ) : AEStronglyMeasurable (fun ω => f (X n ω)) P := by
    exact (hf.measurable.comp_aemeasurable (hXMeas n)).aestronglyMeasurable
  have hX₀fMeas : AEStronglyMeasurable (fun ω => f (X₀ ω)) P := by
    exact (hf.measurable.comp_aemeasurable hX₀Meas).aestronglyMeasurable
  have hχAMeas : Measurable χA := by
    exact measurable_const.indicator hA
  have hχAEM : AEStronglyMeasurable χA P := hχAMeas.aestronglyMeasurable
  have hχAIntegral : ∫ ω, χA ω ∂P = (P A).toReal := by
    calc
      ∫ ω, χA ω ∂P = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := by
        rfl
      _ = (P A).toReal := by
        change (∫ ω, A.indicator 1 ω ∂P) = _
        exact integral_indicator_one hA
  have hXfA_Meas (n : ℕ) :
      AEStronglyMeasurable (A.indicator (fun ω => f (X n ω))) P := by
    exact (aestronglyMeasurable_indicator_iff hA).2 (hXfMeas n).restrict
  have hBoundIntegrable : Integrable (fun _ : Ω => C) P := integrable_const C
  have hXfBound (n : ℕ) : ∀ᵐ ω ∂P, ‖f (X n ω)‖ ≤ C := by
    exact Filter.Eventually.of_forall (fun ω => hfBound (X n ω))
  have hX₀fBound : ∀ᵐ ω ∂P, ‖f (X₀ ω)‖ ≤ C := by
    exact Filter.Eventually.of_forall (fun ω => hfBound (X₀ ω))
  have hAIntegrandBound (n : ℕ) :
      ∀ᵐ ω ∂P, ‖A.indicator (fun ω => f (X n ω)) ω‖ ≤ C := by
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · simpa [Set.indicator_of_mem hω] using hfBound (X n ω)
    · simp [Set.indicator, hω, hC]
  have hPathLimit : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n => f (X n ω)) Filter.atTop (𝓝 (f (X₀ ω))) := by
    filter_upwards [hB.tendsto_nhds_zero] with ω hZero
    have hXconv : Filter.Tendsto (fun n => X n ω) Filter.atTop (𝓝 (X₀ ω)) := by
      apply tendsto_pi_nhds.2
      intro i
      have hε' : Filter.Tendsto (fun n => ε n) Filter.atTop (𝓝 (0 : ℝ≥0)) := by
        exact NNReal.tendsto_coe.1 hεTendsto
      have hIncrement : Filter.Tendsto (fun n => B (ε n) ω) Filter.atTop (𝓝 0) :=
        hZero.comp hε'
      simpa [X, X₀] using tendsto_const_nhds.sub hIncrement
    exact hf.continuousAt.tendsto.comp hXconv
  have hPathLimitA : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n => A.indicator (fun ω => f (X n ω)) ω)
        Filter.atTop (𝓝 (A.indicator (fun ω => f (X₀ ω)) ω)) := by
    filter_upwards [hPathLimit] with ω hω
    by_cases hωA : ω ∈ A
    · simpa [Set.indicator_of_mem hωA] using hω
    · simp [Set.indicator, hωA]
  have hIntA : Filter.Tendsto
      (fun n => ∫ ω, A.indicator (fun ω => f (X n ω)) ω ∂P) Filter.atTop
      (𝓝 (∫ ω, A.indicator (fun ω => f (X₀ ω)) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ : Ω => C)
      hXfA_Meas hBoundIntegrable hAIntegrandBound hPathLimitA
  have hInt : Filter.Tendsto
      (fun n => ∫ ω, f (X n ω) ∂P) Filter.atTop
      (𝓝 (∫ ω, f (X₀ ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ : Ω => C)
      hXfMeas hBoundIntegrable hXfBound hPathLimit
  have hFactor' (n : ℕ) :
      ∫ ω, A.indicator (fun ω => f (X n ω)) ω ∂P =
        (P A).toReal * ∫ ω, f (X n ω) ∂P := by
    have hIndepF : χA ⟂ᵢ[P] (fun ω => f (X n ω)) := by
      simpa [χA, X, Function.comp_def] using
        (hIndependent n (hεPos n) (hεLess n)).comp measurable_id hf.measurable
    have hProduct := hIndepF.integral_fun_mul_eq_mul_integral hχAEM (hXfMeas n)
    have hpoint (ω : Ω) :
        A.indicator (fun ω => f (X n ω)) ω = χA ω * f (X n ω) := by
      by_cases hω : ω ∈ A <;> simp [χA, hω, Set.indicator]
    calc
      ∫ ω, A.indicator (fun ω => f (X n ω)) ω ∂P =
          ∫ ω, χA ω * f (X n ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (∫ ω, χA ω ∂P) * ∫ ω, f (X n ω) ∂P := hProduct
      _ = (P A).toReal * ∫ ω, f (X n ω) ∂P := by rw [hχAIntegral]
  have hRight : Filter.Tendsto
      (fun n => (P A).toReal * ∫ ω, f (X n ω) ∂P) Filter.atTop
      (𝓝 ((P A).toReal * ∫ ω, f (X₀ ω) ∂P)) :=
    tendsto_const_nhds.mul hInt
  have hIntA' := hIntA.congr' (Filter.Eventually.of_forall hFactor')
  have hEq := tendsto_nhds_unique hIntA' hRight
  calc
    ∫ ω in A, f (fun i => B (times i) ω) ∂P =
        ∫ ω, A.indicator (fun ω => f (X₀ ω)) ω ∂P := by
          symm
          exact integral_indicator hA
    _ = (P A).toReal * ∫ ω, f (X₀ ω) ∂P := by
          simpa using hEq

end ProSto.Brownian
