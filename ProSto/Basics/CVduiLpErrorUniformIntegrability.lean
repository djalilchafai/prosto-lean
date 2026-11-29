import ProSto.Basics.CVduiLp
import ProSto.Basics.UniformIntegrabilityValleePoussin

/-!
# Uniform integrability of the powered errors in `cvdui`

Source: `ch-rappels.tex`, lines 949–952. The proof uses the course's
power-domination estimate, the event criterion, and absolute continuity of
the integral of the single function `|X|^p`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Basics.CVduiLpErrorUniformIntegrability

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

/-- If the family of `p`th absolute moments of `Xₙ` is UI and `|X|^p` is
integrable, then the family of `p`th powers of the real errors is UI. The
constant in the pointwise domination is exactly `2^p`, as in
`CVduiLp.abs_sub_rpow_le`. -/
theorem powered_real_errors_haveUniformAbsoluteContinuity
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    {p : ℝ} (hp : 1 ≤ p)
    (hXnUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊ ^ p))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hXpow : ∫⁻ ω, (‖X ω‖₊ ^ p : NNReal) ∂μ < ∞) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω - X ω‖₊ ^ p) := by
  classical
  let A : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω‖₊ ^ p
  let B : Ω → NNReal := fun ω => ‖X ω‖₊ ^ p
  let D : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω - X ω‖₊ ^ p
  let K : ENNReal := (2 : ENNReal) ^ p
  have hAmeas : ∀ n, Measurable (A n) := by
    intro n
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp (hXnmeas n))
  have hBmeas : Measurable B := by
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp hXmeas)
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp
      (measurable_nnnorm.comp ((hXnmeas n).sub hXmeas))
  have hBfinite : ∫⁻ ω, (B ω : ENNReal) ∂μ < ∞ := by
    simpa [B] using hXpow
  have hKtop : K ≠ ∞ := by
    dsimp [K]
    exact (ENNReal.rpow_lt_top_of_nonneg (le_trans (by norm_num) hp) ENNReal.coe_ne_top).ne
  have hKlt : K < ∞ := by
    dsimp [K]
    exact ENNReal.rpow_lt_top_of_nonneg (le_trans (by norm_num) hp) ENNReal.coe_ne_top
  have hKpos : 0 < K := by
    dsimp [K]
    exact ENNReal.rpow_pos (by norm_num) ENNReal.coe_ne_top
  rcases hXnUI with ⟨⟨CA, hCAtop, hAmoment⟩, hAevent⟩
  have hDpoint : ∀ n ω, (D n ω : ENNReal) ≤
      K * ((A n ω : ENNReal) + (B ω : ENNReal)) := by
    intro n ω
    simpa [D, A, B, K, ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using
      (ProSto.Basics.CVduiLp.abs_sub_rpow_le (x := Xn n ω) (y := X ω)
        (le_trans (by norm_num) hp))
  refine ⟨⟨K * (CA + ∫⁻ ω, (B ω : ENNReal) ∂μ),
    ENNReal.mul_lt_top hKlt (ENNReal.add_lt_top.mpr ⟨hCAtop, hBfinite⟩), ?_⟩, ?_⟩
  · intro n
    calc
      ∫⁻ ω, (D n ω : ENNReal) ∂μ ≤
          ∫⁻ ω, K * ((A n ω : ENNReal) + (B ω : ENNReal)) ∂μ := lintegral_mono (hDpoint n)
      _ = K * (∫⁻ ω, (A n ω : ENNReal) ∂μ + ∫⁻ ω, (B ω : ENNReal) ∂μ) := by
        have hsummeas : Measurable (fun ω => (A n ω : ENNReal) + (B ω : ENNReal)) :=
          (hAmeas n).coe_nnreal_ennreal.add hBmeas.coe_nnreal_ennreal
        rw [lintegral_const_mul K hsummeas]
        rw [lintegral_add_left (f := fun ω => (A n ω : ENNReal))
          (g := fun ω => (B ω : ENNReal)) ((hAmeas n).coe_nnreal_ennreal)]
      _ ≤ K * (CA + ∫⁻ ω, (B ω : ENNReal) ∂μ) := by
        gcongr
        exact hAmoment n
  · intro ε hε
    let η : NNReal := ε / (2 * K.toNNReal + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δA, hδA, hAsmall⟩ := hAevent η hη
    obtain ⟨δB, hδB, hBsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (μ := μ) (f := fun ω => (B ω : ENNReal)) hBfinite.ne
      (ENNReal.coe_ne_zero.mpr hη.ne')
    let δB' := min δB 1
    have hδB' : 0 < δB' := lt_min hδB (by norm_num)
    have hδBtop : δB' ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hBhalfTop : δB' / 2 ≠ ∞ := by
      apply ne_of_lt
      have hle : δB' / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact (min_le_right δB 1).trans (by norm_num)
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have hBhalfLt : δB' / 2 < δB' := by
      apply (ENNReal.toReal_lt_toReal hBhalfTop hδBtop).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hp' := ENNReal.toReal_pos (ne_of_gt hδB') hδBtop
      nlinarith
    let δ := min δA (δB' / 2)
    have hδpos : 0 < δ := lt_min hδA (ENNReal.div_pos (ne_of_gt hδB') (by norm_num))
    refine ⟨δ, hδpos, ?_⟩
    intro E hE n
    let F := toMeasurable μ E
    have hEF : E ⊆ F := subset_toMeasurable μ E
    have hFm : MeasurableSet F := measurableSet_toMeasurable μ E
    have hFμ : μ F = μ E := measure_toMeasurable E
    have hFsmall : μ F ≤ δ := by rw [hFμ]; exact hE
    have hFA : μ F ≤ δA := le_trans hFsmall (min_le_left _ _)
    have hFB : μ F < δB' := lt_of_le_of_lt (le_trans hFsmall (min_le_right _ _)) hBhalfLt
    have hAeventF : ProSto.Basics.uiEventMoment μ (A n) F ≤ η := hAsmall F hFA n
    have hBeventF : ProSto.Basics.uiEventMoment μ B F ≤ η := by
      rw [eventMoment_eq_setLIntegral μ B hFm]
      exact (hBsmall F (lt_of_lt_of_le hFB (min_le_left δB 1))).le
    have hDeventF : ProSto.Basics.uiEventMoment μ (D n) F ≤ ε := by
      rw [eventMoment_eq_setLIntegral μ (D n) hFm]
      calc
        ∫⁻ ω in F, (D n ω : ENNReal) ∂μ ≤
            ∫⁻ ω in F, K * ((A n ω : ENNReal) + (B ω : ENNReal)) ∂μ := by
              apply setLIntegral_mono
                (hg := (((hAmeas n).coe_nnreal_ennreal).add hBmeas.coe_nnreal_ennreal).const_mul K)
              intro ω hω
              exact hDpoint n ω
        _ = K * (ProSto.Basics.uiEventMoment μ (A n) F +
            ProSto.Basics.uiEventMoment μ B F) := by
              rw [eventMoment_eq_setLIntegral μ (A n) hFm,
                eventMoment_eq_setLIntegral μ B hFm]
              have hindicator : F.indicator
                  (fun ω => K * ((A n ω : ENNReal) + (B ω : ENNReal))) =
                  (fun ω => K * (F.indicator (fun ω => (A n ω : ENNReal)) ω +
                    F.indicator (fun ω => (B ω : ENNReal)) ω)) := by
                funext ω
                by_cases hω : ω ∈ F <;> simp [hω]
              calc
                ∫⁻ ω in F, K * ((A n ω : ENNReal) + (B ω : ENNReal)) ∂μ =
                    ∫⁻ ω, F.indicator (fun ω => K * ((A n ω : ENNReal) + (B ω : ENNReal))) ω ∂μ :=
                      (lintegral_indicator hFm _).symm
                _ = K * (∫⁻ ω, F.indicator (fun ω => (A n ω : ENNReal)) ω ∂μ +
                    ∫⁻ ω, F.indicator (fun ω => (B ω : ENNReal)) ω ∂μ) := by
                      rw [hindicator]
                      change (∫⁻ ω, K * (F.indicator (fun ω => (A n ω : ENNReal)) ω +
                        F.indicator (fun ω => (B ω : ENNReal)) ω) ∂μ) = _
                      rw [lintegral_const_mul (r := K)
                        (f := fun ω => F.indicator (fun ω => (A n ω : ENNReal)) ω +
                          F.indicator (fun ω => (B ω : ENNReal)) ω)
                        (((hAmeas n).coe_nnreal_ennreal).indicator hFm |>.add
                          (hBmeas.coe_nnreal_ennreal.indicator hFm))]
                      rw [lintegral_add_left
                        (f := fun ω => F.indicator (fun ω => (A n ω : ENNReal)) ω)
                        (g := fun ω => F.indicator (fun ω => (B ω : ENNReal)) ω)
                        (((hAmeas n).coe_nnreal_ennreal).indicator hFm)]
                _ = K * (∫⁻ ω in F, (A n ω : ENNReal) ∂μ +
                    ∫⁻ ω in F, (B ω : ENNReal) ∂μ) := by
                      rw [lintegral_indicator hFm, lintegral_indicator hFm]
        _ ≤ ε := by
              have hcast : K = (K.toNNReal : ENNReal) :=
                (ENNReal.coe_toNNReal hKtop).symm
              calc
                K * (ProSto.Basics.uiEventMoment μ (A n) F +
                    ProSto.Basics.uiEventMoment μ B F) ≤ K * ((η : ENNReal) + η) :=
                  by gcongr
                _ ≤ (ε : ENNReal) := by
                  rw [hcast]
                  apply ENNReal.coe_le_coe.mpr
                  have hηcalc : K.toNNReal * (η + η) ≤ ε := by
                    calc
                      K.toNNReal * (η + η) = (2 * K.toNNReal) * η := by ring
                      _ ≤ (2 * K.toNNReal + 1) * η := by
                        gcongr
                        exact le_add_of_nonneg_right (by norm_num)
                      _ = ε := by
                        dsimp [η]
                        have hden : 2 * K.toNNReal + 1 ≠ 0 := by positivity
                        rw [mul_comm, div_mul_cancel₀ _ hden]
                  simpa [ENNReal.coe_mul, ENNReal.coe_add] using hηcalc
    have hDE : ProSto.Basics.uiEventMoment μ (D n) E ≤
        ProSto.Basics.uiEventMoment μ (D n) F := by
      unfold ProSto.Basics.uiEventMoment
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ E
      · have hωF := hEF hω
        simp [hω, hωF]
      · simp [hω]
    exact hDE.trans hDeventF

end ProSto.Basics.CVduiLpErrorUniformIntegrability
