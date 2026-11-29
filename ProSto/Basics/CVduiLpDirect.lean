import ProSto.Basics.CVduiLp
import ProSto.Basics.CVduiLpErrorSequenceUI
import ProSto.Basics.LpConvergenceInProbability

/-!
# Direct implication of `cvdui` for `p ≥ 1`

Source: `ch-rappels.tex`, lines 945–948. Markov gives convergence in
probability. The UI conclusion uses the finite-head/tail event argument for
powered errors, adds the fixed `|X|^p` term, and applies the `2^p` power bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiLpDirect

variable {Ω : Type*} [MeasurableSpace Ω]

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

/-- Adding a single integrable nonnegative variable preserves the event UI
criterion. The event modulus is shared between the sequence and the fixed
variable, as in the examples used in the course. -/
private theorem hasUniformAbsoluteContinuity_add_fixed
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → NNReal) (hZmeas : ∀ n, Measurable (Z n))
    (hZ : ProSto.Basics.HasUniformAbsoluteContinuity μ Z)
    (V : Ω → NNReal) (hVmeas : Measurable V)
    (hVfinite : ∫⁻ ω, (V ω : ENNReal) ∂μ < ∞) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ (fun n ω => Z n ω + V ω) := by
  classical
  rcases hZ with ⟨⟨C, hCtop, hZmoment⟩, hZevent⟩
  refine ⟨⟨C + ∫⁻ ω, (V ω : ENNReal) ∂μ,
    ENNReal.add_lt_top.mpr ⟨hCtop, hVfinite⟩, ?_⟩, ?_⟩
  · intro n
    have hsum := lintegral_add_left (μ := μ) (hZmeas n).coe_nnreal_ennreal
      (fun ω => (V ω : ENNReal))
    calc
      ∫⁻ ω, ((Z n ω + V ω : NNReal) : ENNReal) ∂μ ≤
          ∫⁻ ω, (Z n ω : ENNReal) + (V ω : ENNReal) ∂μ := by
            apply lintegral_mono
            intro ω
            exact le_of_eq (ENNReal.coe_add _ _)
      _ = (∫⁻ ω, (Z n ω : ENNReal) ∂μ) + ∫⁻ ω, (V ω : ENNReal) ∂μ := hsum
      _ ≤ C + ∫⁻ ω, (V ω : ENNReal) ∂μ := add_le_add (hZmoment n) le_rfl
  · intro ε hε
    let η : NNReal := ε / 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δZ, hδZ, hZsmall⟩ := hZevent η hη
    obtain ⟨δV₀, hδV₀, hVsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (μ := μ) (f := fun ω => (V ω : ENNReal)) hVfinite.ne
      (ENNReal.coe_ne_zero.mpr hη.ne')
    let δV := min δV₀ 1
    have hδV : 0 < δV := lt_min hδV₀ (by norm_num)
    have hδVtop : δV ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hhalfTop : δV / 2 ≠ ∞ := by
      apply ne_of_lt
      have hle : δV / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact (min_le_right δV₀ 1).trans (by norm_num)
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have hhalfLt : δV / 2 < δV := by
      apply (ENNReal.toReal_lt_toReal hhalfTop hδVtop).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hp := ENNReal.toReal_pos (ne_of_gt hδV) hδVtop
      nlinarith
    let δ := min δZ (δV / 2)
    have hδpos : 0 < δ := lt_min hδZ (ENNReal.div_pos (ne_of_gt hδV) (by norm_num))
    refine ⟨δ, hδpos, ?_⟩
    intro A hA n
    let B := toMeasurable μ A
    have hAB : A ⊆ B := subset_toMeasurable μ A
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ A
    have hBμ : μ B = μ A := measure_toMeasurable A
    have hBδ : μ B ≤ δ := by rw [hBμ]; exact hA
    have hBZ : μ B ≤ δZ := le_trans hBδ (min_le_left _ _)
    have hBV : μ B < δV := lt_of_le_of_lt (le_trans hBδ (min_le_right _ _)) hhalfLt
    have hZe : ProSto.Basics.uiEventMoment μ (Z n) B ≤ η := hZsmall B hBZ n
    have hVe : ProSto.Basics.uiEventMoment μ V B ≤ η := by
      rw [eventMoment_eq_setLIntegral μ V hBm]
      exact (hVsmall B (lt_of_lt_of_le hBV (min_le_left δV₀ 1))).le
    have hsumB : ProSto.Basics.uiEventMoment μ (fun ω => Z n ω + V ω) B ≤ ε := by
      rw [eventMoment_eq_setLIntegral μ (fun ω => Z n ω + V ω) hBm]
      calc
        ∫⁻ ω in B, ((Z n ω + V ω : NNReal) : ENNReal) ∂μ ≤
            ∫⁻ ω in B, (Z n ω : ENNReal) + (V ω : ENNReal) ∂μ := by
              apply setLIntegral_mono
                (hg := ((hZmeas n).coe_nnreal_ennreal).add hVmeas.coe_nnreal_ennreal)
              intro ω hω
              exact le_of_eq (ENNReal.coe_add _ _)
        _ = (∫⁻ ω in B, (Z n ω : ENNReal) ∂μ) + ∫⁻ ω in B, (V ω : ENNReal) ∂μ := by
              have hind : B.indicator
                  (fun ω => ((Z n ω + V ω : NNReal) : ENNReal)) =
                  (fun ω => B.indicator (fun ω => (Z n ω : ENNReal)) ω +
                    B.indicator (fun ω => (V ω : ENNReal)) ω) := by
                funext ω
                by_cases hω : ω ∈ B <;> simp [hω, ENNReal.coe_add]
              calc
                ∫⁻ ω in B, ((Z n ω + V ω : NNReal) : ENNReal) ∂μ =
                    ∫⁻ ω, B.indicator (fun ω => ((Z n ω + V ω : NNReal) : ENNReal)) ω ∂μ :=
                      (lintegral_indicator hBm _).symm
                _ = ∫⁻ ω, B.indicator (fun ω => (Z n ω : ENNReal)) ω +
                    B.indicator (fun ω => (V ω : ENNReal)) ω ∂μ := by rw [hind]
                _ = _ := by
                  rw [lintegral_add_left ((hZmeas n).coe_nnreal_ennreal.indicator hBm),
                    lintegral_indicator hBm, lintegral_indicator hBm]
        _ ≤ (η : ENNReal) + η := by
              rw [← eventMoment_eq_setLIntegral μ (Z n) hBm,
                ← eventMoment_eq_setLIntegral μ V hBm]
              exact add_le_add hZe hVe
        _ = (ε : ENNReal) := by simp [η]
    have hDA : ProSto.Basics.uiEventMoment μ (fun ω => Z n ω + V ω) A ≤
        ProSto.Basics.uiEventMoment μ (fun ω => Z n ω + V ω) B := by
      unfold ProSto.Basics.uiEventMoment
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · have hωB := hAB hω
        simp [hω, hωB]
      · simp [hω]
    exact hDA.trans hsumB

/-- Pointwise domination by a finite nonnegative constant preserves the UI
event criterion. -/
private theorem hasUniformAbsoluteContinuity_of_le_const_mul
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y Q : ℕ → Ω → NNReal) (hQmeas : ∀ n, Measurable (Q n))
    (c : NNReal) (hQ : ProSto.Basics.HasUniformAbsoluteContinuity μ Q)
    (hle : ∀ n ω, Y n ω ≤ c * Q n ω) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ Y := by
  classical
  rcases hQ with ⟨⟨C, hCtop, hQmoment⟩, hQevent⟩
  refine ⟨⟨(c : ENNReal) * C, ENNReal.mul_lt_top ENNReal.coe_lt_top hCtop, ?_⟩, ?_⟩
  · intro n
    calc
      ∫⁻ ω, (Y n ω : ENNReal) ∂μ ≤ ∫⁻ ω, (c * Q n ω : ENNReal) ∂μ := by
        apply lintegral_mono
        intro ω
        exact ENNReal.coe_le_coe.mpr (hle n ω)
      _ = (c : ENNReal) * ∫⁻ ω, (Q n ω : ENNReal) ∂μ := by
        rw [lintegral_const_mul (c : ENNReal) ((hQmeas n).coe_nnreal_ennreal)]
      _ ≤ (c : ENNReal) * C := by gcongr; exact hQmoment n
  · intro ε hε
    let η : NNReal := ε / (c + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δ, hδ, hQsmall⟩ := hQevent η hη
    refine ⟨δ, hδ, ?_⟩
    intro A hA n
    let B := toMeasurable μ A
    have hAB : A ⊆ B := subset_toMeasurable μ A
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ A
    have hBμ : μ B = μ A := measure_toMeasurable A
    have hBsmall : μ B ≤ δ := by rw [hBμ]; exact hA
    have hYmono : ProSto.Basics.uiEventMoment μ (Y n) A ≤
        ProSto.Basics.uiEventMoment μ (Y n) B := by
      unfold ProSto.Basics.uiEventMoment
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · have hωB := hAB hω
        simp [hω, hωB]
      · simp [hω]
    have hYB : ProSto.Basics.uiEventMoment μ (Y n) B ≤
        (c : ENNReal) * ProSto.Basics.uiEventMoment μ (Q n) B := by
      rw [eventMoment_eq_setLIntegral μ (Y n) hBm,
        eventMoment_eq_setLIntegral μ (Q n) hBm]
      calc
        ∫⁻ ω in B, (Y n ω : ENNReal) ∂μ ≤
            ∫⁻ ω in B, (c * Q n ω : NNReal) ∂μ := by
              apply setLIntegral_mono ((hQmeas n).const_mul c).coe_nnreal_ennreal
              intro ω hω
              exact ENNReal.coe_le_coe.mpr (hle n ω)
        _ = (c : ENNReal) * ∫⁻ ω in B, (Q n ω : ENNReal) ∂μ := by
              have hind : B.indicator (fun ω => ((c * Q n ω : NNReal) : ENNReal)) =
                  fun ω => (c : ENNReal) * B.indicator (fun ω => (Q n ω : ENNReal)) ω := by
                funext ω
                by_cases hω : ω ∈ B <;> simp [hω, ENNReal.coe_mul]
              calc
                ∫⁻ ω in B, (c * Q n ω : NNReal) ∂μ =
                    ∫⁻ ω, B.indicator (fun ω => ((c * Q n ω : NNReal) : ENNReal)) ω ∂μ :=
                      (lintegral_indicator hBm _).symm
                _ = (c : ENNReal) * ∫⁻ ω, B.indicator (fun ω => (Q n ω : ENNReal)) ω ∂μ := by
                      rw [hind, lintegral_const_mul (c : ENNReal)
                        ((hQmeas n).coe_nnreal_ennreal.indicator hBm)]
                _ = (c : ENNReal) * ∫⁻ ω in B, (Q n ω : ENNReal) ∂μ := by
                      rw [lintegral_indicator hBm]
    calc
      ProSto.Basics.uiEventMoment μ (Y n) A ≤
          (c : ENNReal) * ProSto.Basics.uiEventMoment μ (Q n) B := hYmono.trans hYB
      _ ≤ (c : ENNReal) * (η : ENNReal) := by gcongr; exact hQsmall B hBsmall n
      _ ≤ (ε : ENNReal) := by
        apply ENNReal.coe_le_coe.mpr
        dsimp [η]
        have hmul : c * ε ≤ ε * (c + 1) := by
          nlinarith [show c ≤ c + 1 from le_add_of_nonneg_right (by norm_num : (0 : NNReal) ≤ 1)]
        calc
          c * η = c * ε / (c + 1) := by dsimp [η]; ring
          _ ≤ ε := (div_le_iff₀ (by positivity : (0 : NNReal) < c + 1)).2 hmul

/-- The direct implication in `cvdui` for finite real `p ≥ 1`, stated in
moment-integral form. -/
theorem probability_and_uniformIntegrability_of_error_moment_tendsto_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    {p : ℝ} (hp : 1 ≤ p)
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hXfinite : ∫⁻ ω, (‖X ω‖₊ ^ p : ENNReal) ∂μ < ∞)
    (hErrfinite : ∀ n, ∫⁻ ω, (‖Xn n ω - X ω‖₊ ^ p : ENNReal) ∂μ < ∞)
    (hErr : Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ ^ p : ENNReal) ∂μ)
      atTop (𝓝 0)) :
    (∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ ‖Xn n ω - X ω‖₊}) atTop (𝓝 0)) ∧
    ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊ ^ p) := by
  let E : ℕ → Ω → ℝ := fun n ω => Xn n ω - X ω
  let Z : ℕ → Ω → NNReal := fun n ω => ‖E n ω‖₊ ^ p
  let V : Ω → NNReal := fun ω => ‖X ω‖₊ ^ p
  let Y : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω‖₊ ^ p
  have hEmeas : ∀ n, Measurable (E n) := by intro n; exact (hXnmeas n).sub hXmeas
  have hZmeas : ∀ n, Measurable (Z n) := by
    intro n
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp (hEmeas n))
  have hVmeas : Measurable V :=
    (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp hXmeas)
  have hYmeas : ∀ n, Measurable (Y n) := by
    intro n
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp (hXnmeas n))
  have hZfinite : ∀ n, ∫⁻ ω, (Z n ω : ENNReal) ∂μ < ∞ := by
    intro n
    simpa only [Z, E, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hErrfinite n
  have hVfinite : ∫⁻ ω, (V ω : ENNReal) ∂μ < ∞ := by
    simpa only [V, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hXfinite
  have hZzero : Tendsto (fun n => ∫⁻ ω, (Z n ω : ENNReal) ∂μ) atTop (𝓝 0) := by
    simpa only [Z, E, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hErr
  have hZUI := ProSto.Basics.CVduiLpErrorSequenceUI.hasUniformAbsoluteContinuity_of_lintegral_tendsto_zero
    Z hZmeas hZfinite hZzero
  have hsumUI := hasUniformAbsoluteContinuity_add_fixed Z hZmeas hZUI V hVmeas hVfinite
  let Q : ℕ → Ω → NNReal := fun n ω => Z n ω + V ω
  have hQmeas : ∀ n, Measurable (Q n) := by
    intro n
    exact (hZmeas n).add hVmeas
  let c : NNReal := (2 : NNReal) ^ p
  have hYle : ∀ n ω, Y n ω ≤ c * Q n ω := by
    intro n ω
    have htri : ‖Xn n ω‖₊ ≤ ‖Xn n ω - X ω‖₊ + ‖X ω‖₊ := by
      simpa only [sub_add_cancel] using nnnorm_add_le (Xn n ω - X ω) (X ω)
    have hbase : (‖Xn n ω‖₊ : ENNReal) ≤
        (‖Xn n ω - X ω‖₊ : ENNReal) + (‖X ω‖₊ : ENNReal) := by exact_mod_cast htri
    have hbound : (‖Xn n ω‖₊ : ENNReal) ^ p ≤
        (2 : ENNReal) ^ p * ((‖Xn n ω - X ω‖₊ : ENNReal) ^ p + (‖X ω‖₊ : ENNReal) ^ p) := by
      exact (ENNReal.rpow_le_rpow hbase (le_trans (by norm_num) hp)).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (le_trans (by norm_num) hp))
    have hcast : ((Y n ω : NNReal) : ENNReal) ≤
        ((c * (Z n ω + V ω) : NNReal) : ENNReal) := by
      simpa [Y, Z, V, Q, E, c, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp),
        ENNReal.coe_mul, ENNReal.coe_add] using hbound
    exact ENNReal.coe_le_coe.mp hcast
  have hYUI := hasUniformAbsoluteContinuity_of_le_const_mul Y Q
    hQmeas c hsumUI hYle
  have hprobNN : ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ ‖E n ω‖₊}) atTop (𝓝 0) := by
    intro ε hε
    exact ProSto.Basics.real_moment_tendsto_zero_implies_probability μ E hEmeas
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp)
      (by simpa only [E, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hErr)
      (ε := ε) hε
  have hprob := ProSto.Basics.real_moment_tendsto_zero_implies_probability μ E hEmeas
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp)
    (by simpa only [E, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hErr)
  exact ⟨by simpa [E] using hprob, hYUI⟩

end ProSto.Basics.CVduiLpDirect
