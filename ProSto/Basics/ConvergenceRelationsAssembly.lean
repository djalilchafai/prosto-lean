import ProSto.Basics.LpConvergenceOrder
import ProSto.Basics.LpConvergenceInProbability
import ProSto.Basics.AlmostSureTailEvents
import ProSto.Basics.ProbabilityToLawTestClasses

/-!
# Assembly of the convergence implications

Source: `ch-rappels.tex`, theorem `convergences`, proof lines 298–345.

This module assembles the four arrows in the displayed diagram in the order
used by the proof: Hölder (`Lq → Lp`), Markov (`Lp → probability`), tail
intersections (`almost sure → probability`), and the near/far test-function
split (`probability → law`). The raw moment needed by Markov is recovered from
the `Lp` root by continuity of `x ↦ x^p`. The dominated-convergence shortcut
mentioned after the main proof is not used.

The `Lq` and `Lp` quantities below use the ENNReal moment-root representation
of the source's mean-order convergence. For convergence in law, the source's
two test classes (continuous compact support and continuous periodic) are
stated separately.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Basics

noncomputable section

/-- The `p`th absolute moment of the real error sequence. -/
private def convergenceMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) : ENNReal :=
  ∫⁻ ω, (‖Y n ω‖₊ : ENNReal) ^ p ∂μ

/-- The `Lᵖ` root of the absolute moment, matching the displayed Hölder step
in the course. -/
private def convergenceLpRoot {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) : ENNReal :=
  (convergenceMoment μ Y p n) ^ (1 / p)

/-- Convergence of the `Lᵖ` root implies convergence of the raw `p`th moment.
This is the small continuity passage needed to apply the source's Markov
inequality after the Hölder comparison. -/
private theorem convergenceLpRoot_tendsto_zero_implies_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (hRoot : Tendsto (fun n => convergenceLpRoot μ Y p n) atTop (𝓝 0)) :
    Tendsto (fun n => convergenceMoment μ Y p n) atTop (𝓝 0) := by
  have hPower : Tendsto
      (fun n => (convergenceLpRoot μ Y p n) ^ p) atTop
      (𝓝 ((0 : ENNReal) ^ p)) :=
    ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp hRoot
  have hRootIdentity (n : ℕ) :
      (convergenceLpRoot μ Y p n) ^ p = convergenceMoment μ Y p n := by
    rw [convergenceLpRoot, convergenceMoment, ← ENNReal.rpow_mul]
    simp [one_div, inv_mul_cancel₀ (ne_of_gt hp)]
  simpa only [ENNReal.zero_rpow_of_pos hp, hRootIdentity] using hPower

/-- The course's Hölder and Markov steps assembled: convergence in `Lq`
implies convergence in `Lp`, then convergence in probability. Here `1≤p≤q`.
The conclusion uses the source's threshold events `ε≤|Yₙ|`. -/
theorem real_Lq_convergence_implies_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hLq : Tendsto (fun n => convergenceLpRoot μ Y q n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0) := by
  have hLpRoot : Tendsto (fun n => convergenceLpRoot μ Y p n) atTop (𝓝 0) := by
    simpa [convergenceLpRoot, convergenceMoment] using
      real_moment_order_tendsto_zero μ Y hY hp hpq hLq
  have hLpMoment : Tendsto (fun n => convergenceMoment μ Y p n)
      atTop (𝓝 0) :=
    convergenceLpRoot_tendsto_zero_implies_moment μ Y
      (lt_of_lt_of_le zero_lt_one hp) hLpRoot
  have hLpMomentNN : Tendsto
      (fun n => ∫⁻ ω, ((‖Y n ω‖₊ ^ p : NNReal) : ENNReal) ∂μ)
      atTop (𝓝 0) := by
    convert hLpMoment using 1
    funext n
    unfold convergenceMoment
    apply lintegral_congr
    intro ω
    exact ENNReal.coe_rpow_of_nonneg _ (le_of_lt (lt_of_lt_of_le zero_lt_one hp))
  intro ε hε
  let e : NNReal := ⟨ε, hε.le⟩
  have he : (e : ℝ) = ε := rfl
  have hePos : 0 < e := by exact_mod_cast hε
  have hEventNN : Tendsto
      (fun n => μ {ω | e ≤ ‖Y n ω‖₊}) atTop (𝓝 0) := by
    exact real_moment_tendsto_zero_implies_probability μ Y hY
      (lt_of_lt_of_le zero_lt_one hp) hLpMomentNN e hePos
  have hReal := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hEventNN
  have hSet (n : ℕ) :
      {ω | e ≤ ‖Y n ω‖₊} = {ω | ε ≤ |Y n ω|} := by
    ext ω
    change (e : ℝ) ≤ |Y n ω| ↔ ε ≤ |Y n ω|
    rw [he]
  change Tendsto (fun n => ENNReal.toReal (μ {ω | ε ≤ |Y n ω|}))
    atTop (𝓝 (ENNReal.toReal 0))
  simpa only [Function.comp_def, hSet] using hReal

/-- The source's almost-sure-to-probability argument, from the tail
intersections. For every positive `ε`, the probabilities of
`{ε≤|Yₙ|}` tend to zero. -/
theorem almostSure_convergence_implies_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0) := by
  intro ε hε
  let c : ℝ := ε / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let A : ℕ → Set Ω := fun n => {ω | |Y n ω| ≤ c}
  let B : ℕ → Set Ω := fun n => {ω | ε ≤ |Y n ω|}
  have hA : Tendsto (fun n => μ (A n)) atTop (𝓝 1) := by
    simpa [A] using almostSure_tolerance_event_probability_tendsto_one μ Y hY hAE c hc
  have hSub : Tendsto (fun n => (1 : ENNReal) - μ (A n)) atTop (𝓝 0) := by
    have hPair : Tendsto (fun n => ((1 : ENNReal), μ (A n))) atTop
        (𝓝 ((1 : ENNReal), 1)) := by
      have hConst : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1) :=
        tendsto_const_nhds
      simpa only [nhds_prod_eq] using hConst.prodMk hA
    have hSub' : Tendsto (fun n => (1 : ENNReal) - μ (A n)) atTop
        (𝓝 ((1 : ENNReal) - 1)) := by
      change Tendsto
        ((fun p : ENNReal × ENNReal => p.1 - p.2) ∘
          fun n => ((1 : ENNReal), μ (A n))) atTop (𝓝 ((1 : ENNReal) - 1))
      exact (ENNReal.tendsto_sub (Or.inl (by simp : (1 : ENNReal) ≠ ⊤))).comp hPair
    simpa using hSub'
  have hBad : Tendsto (fun n => μ (B n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hSub δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hAmeas : MeasurableSet (A n) :=
      measurableSet_le (measurable_abs.comp (hY n)) measurable_const
    have hSubset : B n ⊆ (A n)ᶜ := by
      intro ω hω hAω
      dsimp [B] at hω
      dsimp [A] at hAω
      dsimp [c] at hAω
      linarith
    calc
      μ (B n) ≤ μ (A n)ᶜ := measure_mono hSubset
      _ = μ Set.univ - μ (A n) := measure_compl hAmeas (measure_ne_top μ _)
      _ = 1 - μ (A n) := by simp [IsProbabilityMeasure.measure_univ]
      _ ≤ δ := hN n hn
  have hBadReal := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hBad
  change Tendsto (fun n => ENNReal.toReal (μ (B n))) atTop
    (𝓝 (ENNReal.toReal 0))
  simpa only [Function.comp_def] using hBadReal

/-- The final test-function step in the source, specialized to the two classes
used to define convergence in law there. The caller supplies convergence in
probability; the proof uses the explicit near/far split and the successive
choice `η`, then `δ`, then `n`. -/
theorem probability_implies_source_test_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) ∧
    (∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, 0 < c → Function.Periodic f c →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) := by
  constructor
  · intro f hf hSupport
    exact probability_implies_compactSupport_test_expectation_tendsto
      μ Xn X hXn hX hProb f hf hSupport
  · intro f hf c hc hperiod
    exact probability_implies_periodic_test_expectation_tendsto
      μ Xn X hXn hX hProb f hf c hc hperiod

/-- The complete almost-sure-to-law path in the diagram: first the course's
tail-intersection proof gives convergence in probability, then the same
near/far test-function argument yields the two source test classes. -/
theorem almostSure_implies_source_test_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))) :
    (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) ∧
    (∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, 0 < c → Function.Periodic f c →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) := by
  let Y : ℕ → Ω → ℝ := fun n ω => Xn n ω - X ω
  have hY : ∀ n, Measurable (Y n) := fun n => (hXn n).sub hX
  have hAEerror : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
    filter_upwards [hAE] with ω hω
    simpa [Y] using hω.sub_const (X ω)
  have hProb := almostSure_convergence_implies_probability μ Y hY hAEerror
  have hProbDiff : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0) := by
    intro δ hδ
    simpa [Y] using hProb δ hδ
  exact probability_implies_source_test_convergence μ Xn X hXn hX hProbDiff

/-- Assembly of the source convergence diagram for a sequence with both an
`Lq` limit and an almost-sure limit. It returns the `Lp` limit, both
probability implications, and the compact-support/periodic test expectations
obtained from the `Lq` probability bound. The arrows are also available
individually in the preceding theorems. -/
theorem convergence_relations
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hLq : Tendsto (fun n => convergenceLpRoot μ (fun n ω => Xn n ω - X ω) q n)
      atTop (𝓝 0))
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n => convergenceLpRoot μ (fun n ω => Xn n ω - X ω) p n)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) ∧
    ((∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) ∧
     (∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, 0 < c → Function.Periodic f c →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0))) ∧
    ((∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0)) ∧
     (∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, 0 < c → Function.Periodic f c →
      Tendsto (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
        atTop (𝓝 0))) := by
  let Y : ℕ → Ω → ℝ := fun n ω => Xn n ω - X ω
  have hY : ∀ n, Measurable (Y n) := fun n => (hXn n).sub hX
  have hAEerror : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
    filter_upwards [hAE] with ω hω
    simpa [Y] using hω.sub_const (X ω)
  have hLpProb := real_Lq_convergence_implies_probability μ Y hY hp hpq hLq
  have hAEProb := almostSure_convergence_implies_probability μ Y hY hAEerror
  have hLp : Tendsto (fun n => convergenceLpRoot μ Y p n) atTop (𝓝 0) := by
    simpa [convergenceLpRoot, convergenceMoment] using
      real_moment_order_tendsto_zero μ Y hY hp hpq hLq
  have hLpProbDiff : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0) := by
    intro δ hδ
    simpa [Y] using hLpProb δ hδ
  have hAEProbDiff : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0) := by
    intro δ hδ
    simpa [Y] using hAEProb δ hδ
  have hLpLaw := probability_implies_source_test_convergence μ Xn X hXn hX hLpProbDiff
  have hAELaw := probability_implies_source_test_convergence μ Xn X hXn hX hAEProbDiff
  exact ⟨hLp, hLpProbDiff, hAEProbDiff, hLpLaw, hAELaw⟩

end

end ProSto.Basics
