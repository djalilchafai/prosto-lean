import ProSto.Basics.CVduiRealBridge

/-!
# Uniform integrability of real-valued differences

Source: `ch-rappels.tex`, proof of `cvdui`, lines 934–936. The real error is
encoded as `‖Xₙ-X‖₊`. Its uniform absolute continuity follows from the
triangle inequality `‖Xₙ-X‖₊ ≤ ‖Xₙ‖₊ + ‖X‖₊`, splitting the event modulus
between the given family and the single integrable limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiRealDifferenceUI

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem nnnorm_sub_le_add (x y : ℝ) :
    ‖x - y‖₊ ≤ ‖x‖₊ + ‖y‖₊ := by
  exact_mod_cast (norm_sub_le x y)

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

/-- The real-valued epsilon–delta step: if `(Xₙ)` is UI and `X∈L¹`, then
`(|Xₙ-X|)` is UI. The hypotheses use NNReal encodings of absolute values,
which identify the source's nonnegative quantities exactly. -/
theorem hasUniformAbsoluteContinuity_real_error
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    (hXnUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hXintegrable : ∃ C : ENNReal, C < ∞ ∧
      ∫⁻ ω, (‖X ω‖₊ : ENNReal) ∂μ ≤ C) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω - X ω‖₊) := by
  classical
  let U : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω‖₊
  let V : Ω → NNReal := fun ω => ‖X ω‖₊
  let D : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω - X ω‖₊
  have hUmeas : ∀ n, Measurable (U n) := by
    intro n
    exact measurable_nnnorm.comp (hXnmeas n)
  have hVmeas : Measurable V := measurable_nnnorm.comp hXmeas
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact measurable_nnnorm.comp ((hXnmeas n).sub hXmeas)
  have htriangle : ∀ n ω, D n ω ≤ U n ω + V ω := by
    intro n ω
    exact nnnorm_sub_le_add _ _
  rcases hXnUI with ⟨⟨CU, hCUtop, hUmoment⟩, hUevent⟩
  rcases hXintegrable with ⟨CX, hCXtop, hVmoment⟩
  refine ⟨⟨CU + CX, ENNReal.add_lt_top.mpr ⟨hCUtop, hCXtop⟩, ?_⟩, ?_⟩
  · intro n
    calc
      ∫⁻ ω, (D n ω : ENNReal) ∂μ ≤
          ∫⁻ ω, ((U n ω : ENNReal) + (V ω : ENNReal)) ∂μ := by
            apply lintegral_mono
            intro ω
            exact ENNReal.coe_le_coe.mpr (htriangle n ω)
      _ = (∫⁻ ω, (U n ω : ENNReal) ∂μ) +
          ∫⁻ ω, (V ω : ENNReal) ∂μ := by
            exact lintegral_add_left (hUmeas n).coe_nnreal_ennreal _
      _ ≤ CU + CX := add_le_add (hUmoment n) hVmoment
  · intro ε hε
    obtain ⟨δU, hδU, hUsmall⟩ := hUevent (ε / 2) (by positivity)
    obtain ⟨δV, hδV, hVsmall⟩ :=
      exists_pos_setLIntegral_lt_of_measure_lt (μ := μ)
        (f := fun ω => (V ω : ENNReal))
        (ne_of_lt (lt_of_le_of_lt hVmoment hCXtop))
        (ENNReal.coe_ne_zero.mpr (by positivity : (ε / 2 : NNReal) ≠ 0))
    let δV' := min δV 1
    have hδV' : 0 < δV' := lt_min hδV (by norm_num : (0 : ENNReal) < 1)
    have hVsmall' : ∀ A, μ A < δV' →
        ∫⁻ ω in A, (V ω : ENNReal) ∂μ < (ε / 2 : NNReal) := by
      intro A hA
      exact hVsmall A (lt_of_lt_of_le hA (min_le_left _ _))
    let δ := min δU (δV' / 2)
    have hδV'top : δV' ≠ ∞ := by
      apply ne_of_lt
      exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    have hhalfTop : δV' / 2 ≠ ∞ := by
      apply ne_of_lt
      have hhalf_le_one : δV' / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num : (2 : ENNReal) ≠ 0)
          (by norm_num : (2 : ENNReal) ≠ ∞)]
        exact (min_le_right δV 1).trans (by norm_num)
      exact lt_of_le_of_lt hhalf_le_one ENNReal.one_lt_top
    have hhalflt : δV' / 2 < δV' := by
      apply (ENNReal.toReal_lt_toReal hhalfTop hδV'top).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hpos : 0 < δV'.toReal := ENNReal.toReal_pos (ne_of_gt hδV') hδV'top
      nlinarith
    have hhalfpos : 0 < δV' / 2 := ENNReal.div_pos (ne_of_gt hδV') (by norm_num)
    have hδpos : 0 < δ := lt_min hδU hhalfpos
    refine ⟨δ, hδpos, ?_⟩
    intro A hAμ n
    let B := toMeasurable μ A
    have hAB : A ⊆ B := subset_toMeasurable μ A
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ A
    have hBμ : μ B = μ A := measure_toMeasurable A
    have hBμle : μ B ≤ δ := by rw [hBμ]; exact hAμ
    have hBδU : μ B ≤ δU := le_trans hBμle (min_le_left _ _)
    have hBδV : μ B < δV' :=
      lt_of_le_of_lt (le_trans hBμle (min_le_right _ _)) hhalflt
    have hUB : ProSto.Basics.uiEventMoment μ (U n) B ≤
        ((ε / 2 : NNReal) : ENNReal) := by
      simpa using hUsmall B hBδU n
    have hVB : ProSto.Basics.uiEventMoment μ V B ≤
        ((ε / 2 : NNReal) : ENNReal) := by
      rw [eventMoment_eq_setLIntegral μ V hBm]
      exact (hVsmall' B hBδV).le
    have hsum : ProSto.Basics.uiEventMoment μ (U n) B +
        ProSto.Basics.uiEventMoment μ V B ≤ (ε : ENNReal) := by
      calc
        _ ≤ ((ε / 2 : NNReal) : ENNReal) + ((ε / 2 : NNReal) : ENNReal) :=
          add_le_add hUB hVB
        _ = (ε : ENNReal) := by simp
    have hDle : ProSto.Basics.uiEventMoment μ (D n) B ≤
        ProSto.Basics.uiEventMoment μ (U n) B +
        ProSto.Basics.uiEventMoment μ V B := by
      unfold ProSto.Basics.uiEventMoment
      let f : Ω → ENNReal := B.indicator (fun ω => (U n ω : ENNReal))
      let g : Ω → ENNReal := B.indicator (fun ω => (V ω : ENNReal))
      have hf : Measurable f := (hUmeas n).coe_nnreal_ennreal.indicator hBm
      have hpoint : ∀ ω, B.indicator (fun ω => (D n ω : ENNReal)) ω ≤ f ω + g ω := by
        intro ω
        by_cases hω : ω ∈ B
        · simp [f, g, Set.indicator, hω]
          exact ENNReal.coe_le_coe.mpr (htriangle n ω)
        · simp [f, g, Set.indicator, hω]
      calc
        ∫⁻ ω, B.indicator (fun ω => (D n ω : ENNReal)) ω ∂μ ≤
            ∫⁻ ω, f ω + g ω ∂μ := lintegral_mono hpoint
        _ = (∫⁻ ω, f ω ∂μ) + ∫⁻ ω, g ω ∂μ := lintegral_add_left hf g
        _ = ProSto.Basics.uiEventMoment μ (U n) B +
            ProSto.Basics.uiEventMoment μ V B := by
              simp [f, g, ProSto.Basics.uiEventMoment, Set.indicator]
    have hDA : ProSto.Basics.uiEventMoment μ (D n) A ≤
        ProSto.Basics.uiEventMoment μ (D n) B := by
      unfold ProSto.Basics.uiEventMoment
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · have hωB : ω ∈ B := hAB hω
        simp [hω, hωB]
      · simp [hω]
    exact hDA.trans (hDle.trans hsum)

/-- Complete real-valued `cvdui` step: uniform integrability of the input
absolute values and integrability of the limit give UI of the errors; their
convergence in probability then gives convergence of the first moments. -/
theorem tendsto_integral_abs_real_error_of_UI_and_probability
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    (hXnUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hXintegrable : ∃ C : ENNReal, C < ∞ ∧
      ∫⁻ ω, (‖X ω‖₊ : ENNReal) ∂μ ≤ C)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ENNReal) ∂μ)
      atTop (𝓝 0) := by
  have hDUI := hasUniformAbsoluteContinuity_real_error
    Xn hXnmeas hXnUI X hXmeas hXintegrable
  exact ProSto.Basics.CVduiRealBridge.tendsto_integral_abs_real_error
    Xn hXnmeas X hXmeas hDUI hprob

end ProSto.Basics.CVduiRealDifferenceUI
