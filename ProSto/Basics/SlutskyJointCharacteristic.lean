import ProSto.Basics.SlutskyCharacteristicExpectation
import ProSto.Basics.SlutskyConstantCoordinate

/-!
# Slutsky's characteristic-function assembly

Source: `ch-rappels.tex`, proof of Slutsky's lemma, lines 599–617.

This module joins the near/far perturbation estimate with the
constant-coordinate characteristic-function limit. Its conclusion is
convergence of the joint characteristic-function integrals. It does not
assert convergence in law of the pairs: that final implication requires the
joint version of Lévy's continuity theorem, which is not part of this step.

The uniform-continuity modulus and threshold probabilities expressing
convergence in probability remain explicit inputs for the source's Heine and
probability-threshold steps. The integrability of both terms in the split is
derived from measurability, the unit norm of the complex exponentials, and the
probability-measure assumption.
-/

open MeasureTheory Filter Topology

namespace ProSto.Basics

/-- The assembled joint characteristic-function limit in Slutsky's proof.
`hUniform` is the modulus supplied by uniform continuity of the exponential
at the fixed frequency `s`; `hYprob` is the threshold formulation of
`Yₙ → y` in probability. The perturbation and constant-coordinate terms are
shown integrable from their measurability and uniform norm bounds.

This is a characteristic-function conclusion only, not yet convergence in
law of the pairs. -/
theorem joint_characteristic_integral_tendsto_of_slutsky_inputs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn Y : ℕ → Ω → ℝ) (X : Ω → ℝ) (y : ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hYn : ∀ n, Measurable (Y n))
    (hX : Measurable X)
    (hLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (X ω) ∂μ)))
    (hYprob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => μ.real {ω | η ≤ |Y n ω - y|}) atTop (𝓝 0))
    (hUniform : ∀ s ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ u v : ℝ, |u - v| < η →
        ‖Complex.exp ((s * u : ℝ) * Complex.I) -
          Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤ ε)
    (t s : ℝ) :
    Tendsto
      (fun n => ∫ ω, Complex.exp
        ((t * Xn n ω + s * Y n ω : ℝ) * Complex.I) ∂μ)
      atTop
      (𝓝 (∫ ω, Complex.exp
        ((t * X ω + s * y : ℝ) * Complex.I) ∂μ)) := by
  let phase : ℕ → Ω → ℂ := fun n ω =>
    Complex.exp ((t * Xn n ω : ℝ) * Complex.I)
  have hPhaseMeas (n : ℕ) : Measurable (phase n) := by
    apply Complex.continuous_exp.measurable.comp
    exact (Complex.continuous_ofReal.mul_const Complex.I).measurable.comp
      (measurable_const.mul (hXn n))
  have hphase : ∀ n ω, ‖phase n ω‖ = 1 := by
    intro n ω
    change ‖Complex.exp ((t * Xn n ω : ℝ) * Complex.I)‖ = 1
    rw [Complex.norm_exp_ofReal_mul_I]
  have hYPhaseMeas (n : ℕ) : Measurable (fun ω =>
      Complex.exp ((s * Y n ω : ℝ) * Complex.I)) := by
    apply Complex.continuous_exp.measurable.comp
    exact (Complex.continuous_ofReal.mul_const Complex.I).measurable.comp
      (measurable_const.mul (hYn n))
  have hYPhaseNorm (n : ℕ) (ω : Ω) :
      ‖Complex.exp ((s * Y n ω : ℝ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
  have hPerturbInt (n : ℕ) : Integrable (fun ω => phase n ω *
      (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
        Complex.exp ((s * y : ℝ) * Complex.I))) μ := by
    apply Integrable.of_bound
      ((hPhaseMeas n).mul ((hYPhaseMeas n).sub measurable_const)).aestronglyMeasurable 2
    filter_upwards with ω
    change ‖phase n ω * (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
      Complex.exp ((s * y : ℝ) * Complex.I))‖ ≤ 2
    rw [norm_mul, hphase n ω, one_mul]
    calc
      ‖Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
          Complex.exp ((s * y : ℝ) * Complex.I)‖ ≤
          ‖Complex.exp ((s * Y n ω : ℝ) * Complex.I)‖ +
            ‖Complex.exp ((s * y : ℝ) * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hYPhaseNorm, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have hConstPhaseMeas (n : ℕ) : Measurable (fun ω =>
      Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I)) := by
    apply Complex.continuous_exp.measurable.comp
    exact (Complex.continuous_ofReal.mul_const Complex.I).measurable.comp
      ((measurable_const.mul (hXn n)).add measurable_const)
  have hConstInt (n : ℕ) : Integrable
      (fun ω => Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I)) μ := by
    apply Integrable.of_bound (hConstPhaseMeas n).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Complex.norm_exp_ofReal_mul_I]
  have hPerturb : Tendsto
      (fun n => ‖∫ ω, phase n ω *
        (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
          Complex.exp ((s * y : ℝ) * Complex.I)) ∂μ‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let ε := δ / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨η, hη, hmod⟩ := hUniform s ε hε
    have hprob := hYprob η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprob ε hε
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => by
      have hdistProb := hN n hn
      have hpNonneg : 0 ≤ μ.real {ω | η ≤ |Y n ω - y|} := by
        rw [Measure.real_def]
        exact ENNReal.toReal_nonneg
      have hbound := slutsky_characteristic_expectation_perturbation
        μ Y y s η ε hε hYn phase hphase hmod N
        (fun k hk => by
          have hdk := hN k hk
          have hpk : 0 ≤ μ.real {ω | η ≤ |Y k ω - y|} := by
            rw [Measure.real_def]
            exact ENNReal.toReal_nonneg
          simpa [Real.dist_eq, abs_of_nonneg hpk] using le_of_lt hdk)
        (hPerturbInt)
      have h := hbound n hn
      have hdist : dist
          ‖∫ ω, phase n ω *
            (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
              Complex.exp ((s * y : ℝ) * Complex.I)) ∂μ‖ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        dsimp [ε] at h
        linarith
      exact hdist⟩
  have hConst := constant_coordinate_characteristic_integral_tendsto
    μ Xn X hXn hX hLaw t s y
  let perturb : ℕ → Ω → ℂ := fun n ω => phase n ω *
    (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
      Complex.exp ((s * y : ℝ) * Complex.I))
  have hPerturbComplex : Tendsto (fun n => ∫ ω, perturb n ω ∂μ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have he := (Metric.tendsto_nhds.1 hPerturb) δ hδ
    filter_upwards [he] with n hn
    simpa [perturb, Complex.dist_eq, Real.dist_eq] using hn
  have hSum := hConst.add hPerturbComplex
  have hIdentity (n : ℕ) :
      (∫ ω, Complex.exp
        ((t * Xn n ω + s * Y n ω : ℝ) * Complex.I) ∂μ) =
      (∫ ω, Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I) ∂μ) +
        ∫ ω, perturb n ω ∂μ := by
    rw [← integral_add (hConstInt n) (hPerturbInt n)]
    apply integral_congr_ae
    filter_upwards with ω
    have hsum : ((t * Xn n ω + s * Y n ω : ℝ) * Complex.I) =
        (t * Xn n ω : ℝ) * Complex.I + (s * Y n ω : ℝ) * Complex.I := by
      push_cast
      ring
    have hconst : ((t * Xn n ω + s * y : ℝ) * Complex.I) =
        (t * Xn n ω : ℝ) * Complex.I + (s * y : ℝ) * Complex.I := by
      push_cast
      ring
    simp only [hsum, hconst, Complex.exp_add, phase]
    ring_nf
  simpa only [hIdentity, add_zero] using hSum

end ProSto.Basics
