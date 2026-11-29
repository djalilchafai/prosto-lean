import ProSto.Basics.LpConvergenceInProbability
import ProSto.Basics.CVduiRealDifferenceUI

/-!
# Direct direction of `cvdui`

Source: `ch-rappels.tex`, proof of `cvdui`, lines 918–921. The Markov step
uses the already formalized first-moment-to-probability argument. Uniform
integrability of `{Xₙ} ∪ {X}` is proved by the source-style event criterion:
the tail of the L¹-convergent errors is small in total integral, while the
finite initial segment is dominated by a single integrable finite sum.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiDirect

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ofReal_abs_eq_coe_nnnorm (x : ℝ) :
    ENNReal.ofReal |x| = (‖x‖₊ : ENNReal) := by
  simpa [Real.norm_eq_abs] using (ENNReal.coe_nnreal_eq (‖x‖₊)).symm

private theorem eventMoment_eq_setLIntegral (μ : Measure Ω) (Z : Ω → NNReal)
    {A : Set Ω} (hA : MeasurableSet A) :
    ProSto.Basics.uiEventMoment μ Z A = ∫⁻ ω in A, (Z ω : ENNReal) ∂μ := by
  classical
  unfold ProSto.Basics.uiEventMoment
  rw [show (fun ω => if ω ∈ A then (Z ω : ENNReal) else 0) =
      A.indicator (fun ω => (Z ω : ENNReal)) from by
        funext ω
        by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]]
  exact lintegral_indicator hA _

private theorem nnnorm_add_le (x y : ℝ) :
    ‖x + y‖₊ ≤ ‖x‖₊ + ‖y‖₊ := by
  exact_mod_cast (norm_add_le x y)

/-- The fixed-integrable-variable and L¹-null-error criterion needed for the
UI of `{Xₙ} ∪ {X}`. -/
private theorem hasUI_option_family_of_error_tendsto_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → NNReal) (hZmeas : ∀ n, Measurable (Z n))
    (hZfinite : ∀ n, ∫⁻ ω, (Z n ω : ENNReal) ∂μ < ∞)
    (hZtendsto : Tendsto (fun n => ∫⁻ ω, (Z n ω : ENNReal) ∂μ)
      atTop (𝓝 0))
    (V : Ω → NNReal) (hVmeas : Measurable V)
    (hVfinite : ∫⁻ ω, (V ω : ENNReal) ∂μ < ∞)
    (Y : Option ℕ → Ω → NNReal) (hYmeas : ∀ i, Measurable (Y i))
    (hYle : ∀ i ω, Y i ω ≤ match i with
      | none => V ω
      | some n => Z n ω + V ω) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ Y := by
  classical
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hZtendsto) 1 (by norm_num)
  let S₁ : Ω → ENNReal := fun ω => ∑ k ∈ Finset.range N₁, (Z k ω : ENNReal)
  have hS₁meas : Measurable S₁ := by
    exact Finset.measurable_sum _ (fun k hk => (hZmeas k).coe_nnreal_ennreal)
  have hS₁integral : ∫⁻ ω, S₁ ω ∂μ =
      ∑ k ∈ Finset.range N₁, ∫⁻ ω, (Z k ω : ENNReal) ∂μ := by
    exact lintegral_finsetSum (Finset.range N₁)
      (fun k hk => (hZmeas k).coe_nnreal_ennreal)
  have hS₁finite : ∫⁻ ω, S₁ ω ∂μ < ∞ := by
    rw [hS₁integral]
    exact ENNReal.sum_lt_top.mpr (fun k hk => hZfinite k)
  have hZleS₁ : ∀ n, n < N₁ → ∀ ω, (Z n ω : ENNReal) ≤ S₁ ω := by
    intro n hn ω
    dsimp [S₁]
    exact Finset.single_le_sum (f := fun k => (Z k ω : ENNReal))
      (fun k hk => by positivity)
      (Finset.mem_range.mpr hn)
  have hZbound : ∀ n, ∫⁻ ω, (Z n ω : ENNReal) ∂μ ≤
      (∫⁻ ω, S₁ ω ∂μ) + 1 := by
    intro n
    by_cases hn : n < N₁
    · calc
        ∫⁻ ω, (Z n ω : ENNReal) ∂μ ≤ ∫⁻ ω, S₁ ω ∂μ := by
          apply lintegral_mono
          intro ω
          exact hZleS₁ n hn ω
        _ ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 := le_add_of_nonneg_right (by positivity)
    · have htail := hN₁ n (le_of_not_gt hn)
      exact htail.trans
        (calc
          1 = 0 + 1 := by simp
          _ ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 := by simp [add_comm])
  refine ⟨⟨(∫⁻ ω, S₁ ω ∂μ) + 1 +
      (∫⁻ ω, (V ω : ENNReal) ∂μ), ?_, ?_⟩, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hS₁finite, by norm_num⟩, hVfinite⟩
  · intro i
    cases i with
    | none =>
        calc
          ∫⁻ ω, (Y none ω : ENNReal) ∂μ ≤ ∫⁻ ω, (V ω : ENNReal) ∂μ := by
            apply lintegral_mono
            intro ω
            exact ENNReal.coe_le_coe.mpr (hYle none ω)
          _ ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 + ∫⁻ ω, (V ω : ENNReal) ∂μ := by
            calc
              ∫⁻ ω, (V ω : ENNReal) ∂μ = 0 + ∫⁻ ω, (V ω : ENNReal) ∂μ := by simp
              _ ≤ ((∫⁻ ω, S₁ ω ∂μ) + 1) + ∫⁻ ω, (V ω : ENNReal) ∂μ := by
                have hn : (0 : ENNReal) ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 := by positivity
                simpa only [zero_add] using
                  (le_add_of_nonneg_left hn :
                    (∫⁻ ω, (V ω : ENNReal) ∂μ) ≤
                      ((∫⁻ ω, S₁ ω ∂μ) + 1) + ∫⁻ ω, (V ω : ENNReal) ∂μ)
    | some n =>
        have hsum := lintegral_add_left (μ := μ) (hZmeas n).coe_nnreal_ennreal
          (fun ω => (V ω : ENNReal))
        calc
          ∫⁻ ω, (Y (some n) ω : ENNReal) ∂μ ≤
              ∫⁻ ω, (Z n ω : ENNReal) + (V ω : ENNReal) ∂μ := by
                apply lintegral_mono
                intro ω
                exact ENNReal.coe_le_coe.mpr (hYle (some n) ω)
          _ = (∫⁻ ω, (Z n ω : ENNReal) ∂μ) +
              ∫⁻ ω, (V ω : ENNReal) ∂μ := hsum
          _ ≤ (∫⁻ ω, (S₁ ω : ENNReal) ∂μ) + 1 +
              ∫⁻ ω, (V ω : ENNReal) ∂μ := add_le_add_left (hZbound n) _
  · intro ε hε
    let η : NNReal := ε / 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hZtendsto) (η : ENNReal)
      (ENNReal.coe_pos.mpr hη)
    let S : Ω → ENNReal := fun ω => ∑ k ∈ Finset.range N, (Z k ω : ENNReal)
    have hSmeas : Measurable S := Finset.measurable_sum _
      (fun k hk => (hZmeas k).coe_nnreal_ennreal)
    have hSintegral : ∫⁻ ω, S ω ∂μ =
        ∑ k ∈ Finset.range N, ∫⁻ ω, (Z k ω : ENNReal) ∂μ := by
      exact lintegral_finsetSum (Finset.range N)
        (fun k hk => (hZmeas k).coe_nnreal_ennreal)
    have hSfinite : ∫⁻ ω, S ω ∂μ < ∞ := by
      rw [hSintegral]
      exact ENNReal.sum_lt_top.mpr (fun k hk => hZfinite k)
    obtain ⟨δV, hδV, hVsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (μ := μ) (f := fun ω => (V ω : ENNReal)) hVfinite.ne
      (ENNReal.coe_ne_zero.mpr hη.ne')
    obtain ⟨δS, hδS, hSsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (μ := μ) (f := S) hSfinite.ne
      (ENNReal.coe_ne_zero.mpr hη.ne')
    let δV' := min δV 1
    let δS' := min δS 1
    have hδV'pos : 0 < δV' := lt_min hδV (by norm_num)
    have hδS'pos : 0 < δS' := lt_min hδS (by norm_num)
    have hδV'top : δV' ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hδS'top : δS' ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hVhalfTop : δV' / 2 ≠ ∞ := by
      apply ne_of_lt
      have hle : δV' / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact (min_le_right δV 1).trans (by norm_num)
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have hShalfTop : δS' / 2 ≠ ∞ := by
      apply ne_of_lt
      have hle : δS' / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact (min_le_right δS 1).trans (by norm_num)
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have hVhalf : δV' / 2 < δV' := by
      apply (ENNReal.toReal_lt_toReal hVhalfTop hδV'top).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hp := ENNReal.toReal_pos (ne_of_gt hδV'pos) hδV'top
      nlinarith
    have hShalf : δS' / 2 < δS' := by
      apply (ENNReal.toReal_lt_toReal hShalfTop hδS'top).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hp := ENNReal.toReal_pos (ne_of_gt hδS'pos) hδS'top
      nlinarith
    let δ := min (δV' / 2) (δS' / 2)
    have hδpos : 0 < δ := lt_min (ENNReal.div_pos (ne_of_gt hδV'pos) (by norm_num))
      (ENNReal.div_pos (ne_of_gt hδS'pos) (by norm_num))
    refine ⟨δ, hδpos, ?_⟩
    intro A hA i
    let B := toMeasurable μ A
    have hAB : A ⊆ B := subset_toMeasurable μ A
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ A
    have hBμ : μ B = μ A := measure_toMeasurable A
    have hBsmall : μ B ≤ δ := by rw [hBμ]; exact hA
    have hBV : μ B < δV' := lt_of_le_of_lt (le_trans hBsmall (min_le_left _ _)) hVhalf
    have hBS : μ B < δS' := lt_of_le_of_lt (le_trans hBsmall (min_le_right _ _)) hShalf
    have hVevent : ∫⁻ ω in B, (V ω : ENNReal) ∂μ < (η : ENNReal) :=
      hVsmall B (lt_of_lt_of_le hBV (min_le_left _ _))
    have hSevent : ∫⁻ ω in B, S ω ∂μ < (η : ENNReal) :=
      hSsmall B (lt_of_lt_of_le hBS (min_le_left _ _))
    have hZevent : ∀ n, ∫⁻ ω in B, (Z n ω : ENNReal) ∂μ ≤ (η : ENNReal) := by
      intro n
      by_cases hn : n < N
      · have hpoint : ∀ ω, (Z n ω : ENNReal) ≤ S ω := by
          intro ω
          dsimp [S]
          exact Finset.single_le_sum (f := fun k => (Z k ω : ENNReal))
            (fun k hk => by positivity)
            (Finset.mem_range.mpr hn)
        have hmono : ∫⁻ ω in B, (Z n ω : ENNReal) ∂μ ≤ ∫⁻ ω in B, S ω ∂μ := by
          apply lintegral_mono
          intro ω
          exact hpoint ω
        exact hmono.trans hSevent.le
      · have htail : ∫⁻ ω, (Z n ω : ENNReal) ∂μ ≤ (η : ENNReal) := hN n (le_of_not_gt hn)
        exact (setLIntegral_le_lintegral _ _).trans htail
    cases i with
    | none =>
        have hsmall : ProSto.Basics.uiEventMoment μ (Y none) B ≤ ε := by
          calc
            ProSto.Basics.uiEventMoment μ (Y none) B ≤ ProSto.Basics.uiEventMoment μ V B := by
              unfold ProSto.Basics.uiEventMoment
              apply lintegral_mono
              intro ω
              by_cases hω : ω ∈ B
              · simpa [hω] using ENNReal.coe_le_coe.mpr (hYle none ω)
              · simp [hω]
            _ = ∫⁻ ω in B, (V ω : ENNReal) ∂μ :=
              eventMoment_eq_setLIntegral μ V hBm
            _ ≤ (η : ENNReal) := hVevent.le
            _ ≤ (ε : ENNReal) := by
              apply ENNReal.coe_le_coe.mpr
              dsimp [η]
              nlinarith [hε]
        have hDA : ProSto.Basics.uiEventMoment μ (Y none) A ≤
            ProSto.Basics.uiEventMoment μ (Y none) B := by
          unfold ProSto.Basics.uiEventMoment
          apply lintegral_mono
          intro ω
          by_cases hω : ω ∈ A
          · have hωB := hAB hω
            simp [hω, hωB]
          · simp [hω]
        exact hDA.trans hsmall
    | some n =>
        have hsumEvent : ProSto.Basics.uiEventMoment μ (Y (some n)) B ≤ ε := by
          have hsplit : ProSto.Basics.uiEventMoment μ (Y (some n)) B ≤
              (∫⁻ ω in B, (Z n ω : ENNReal) ∂μ) +
              ∫⁻ ω in B, (V ω : ENNReal) ∂μ := by
            rw [eventMoment_eq_setLIntegral μ (Y (some n)) hBm]
            calc
              ∫⁻ ω in B, (Y (some n) ω : ENNReal) ∂μ ≤
                  ∫⁻ ω in B, (Z n ω : ENNReal) + (V ω : ENNReal) ∂μ := by
                    apply lintegral_mono
                    intro ω
                    exact ENNReal.coe_le_coe.mpr (hYle (some n) ω)
              _ = _ := by
                rw [lintegral_add_left ((hZmeas n).coe_nnreal_ennreal)]
          calc
            ProSto.Basics.uiEventMoment μ (Y (some n)) B ≤
                (η : ENNReal) + (η : ENNReal) := by
              exact hsplit.trans (add_le_add (hZevent n) hVevent.le)
            _ = (ε : ENNReal) := by simp [η]
        have hDA : ProSto.Basics.uiEventMoment μ (Y (some n)) A ≤
            ProSto.Basics.uiEventMoment μ (Y (some n)) B := by
          unfold ProSto.Basics.uiEventMoment
          apply lintegral_mono
          intro ω
          by_cases hω : ω ∈ A
          · have hωB := hAB hω
            simp [hω, hωB]
          · simp [hω]
        exact hDA.trans hsumEvent

/-- Direct implication in `cvdui`: L¹ convergence implies convergence in
probability by Markov, and the sequence together with its limit is UI. -/
theorem tendsto_probability_and_union_UI_of_tendsto_l1
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    (hXnL1 : ∀ n, Integrable (Xn n) μ)
    (X : Ω → ℝ) (hXmeas : Measurable X) (hXL1 : Integrable X μ)
    (hL1 : Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ENNReal) ∂μ)
      atTop (𝓝 0)) :
    (∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ ‖Xn n ω - X ω‖₊}) atTop (𝓝 0)) ∧
    ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun i : Option ℕ => fun ω =>
        match i with
        | none => ‖X ω‖₊
        | some n => ‖Xn n ω‖₊) := by
  let E : ℕ → Ω → ℝ := fun n ω => Xn n ω - X ω
  let D : ℕ → Ω → NNReal := fun n ω => ‖E n ω‖₊
  let V : Ω → NNReal := fun ω => ‖X ω‖₊
  let Y : Option ℕ → Ω → NNReal := fun i ω =>
    match i with
    | none => ‖X ω‖₊
    | some n => ‖Xn n ω‖₊
  have hEmeas : ∀ n, Measurable (E n) := by
    intro n
    exact (hXnmeas n).sub hXmeas
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact measurable_nnnorm.comp (hEmeas n)
  have hVmeas : Measurable V := measurable_nnnorm.comp hXmeas
  have hYmeas : ∀ i, Measurable (Y i) := by
    intro i
    cases i with
    | none => exact hVmeas
    | some n => exact measurable_nnnorm.comp (hXnmeas n)
  have hDfinite : ∀ n, ∫⁻ ω, (D n ω : ENNReal) ∂μ < ∞ := by
    intro n
    have hEint : Integrable (E n) μ := (hXnL1 n).sub hXL1
    have hfinite : ∫⁻ ω, ENNReal.ofReal ‖E n ω‖ ∂μ < ∞ :=
      (hasFiniteIntegral_iff_norm (E n)).mp hEint.hasFiniteIntegral
    simpa only [D, E, ofReal_abs_eq_coe_nnnorm, Real.norm_eq_abs] using hfinite
  have hVfinite : ∫⁻ ω, (V ω : ENNReal) ∂μ < ∞ := by
    have hfinite : ∫⁻ ω, ENNReal.ofReal ‖X ω‖ ∂μ < ∞ :=
      (hasFiniteIntegral_iff_norm X).mp hXL1.hasFiniteIntegral
    simpa only [V, ofReal_abs_eq_coe_nnnorm, Real.norm_eq_abs] using hfinite
  have hYle : ∀ i ω, Y i ω ≤ match i with
      | none => V ω
      | some n => D n ω + V ω := by
    intro i ω
    cases i with
    | none => simp [Y, V]
    | some n =>
      dsimp [Y, D, V, E]
      simpa [sub_add_cancel] using nnnorm_add_le (Xn n ω - X ω) (X ω)
  have hUI := hasUI_option_family_of_error_tendsto_zero
    (μ := μ) D hDmeas hDfinite (by simpa [D, E] using hL1)
    V hVmeas hVfinite Y hYmeas hYle
  have hprob := ProSto.Basics.real_moment_tendsto_zero_implies_probability
    μ E hEmeas (p := 1) (by norm_num)
    (by simpa [E] using hL1)
  exact ⟨by simpa [D, E] using hprob, by simpa [Y] using hUI⟩

end ProSto.Basics.CVduiDirect

