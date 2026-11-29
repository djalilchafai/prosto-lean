import ProSto.Basics.UniformIntegrabilityValleePoussin

/-!
# UI of a sequence whose first moments vanish

Source: `ch-rappels.tex`, the finite-initial-segment argument used in the
examples preceding `cvdui`. A finite initial sum controls the head, while the
remaining variables have small total integral.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiLpErrorSequenceUI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A nonnegative sequence with finite individual moments and moments tending
to zero is uniformly absolutely continuous in the course's event criterion.
The proof uses a finite initial sum for the head and the small total moments
for the tail. -/
theorem hasUniformAbsoluteContinuity_of_lintegral_tendsto_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → NNReal) (hZmeas : ∀ n, Measurable (Z n))
    (hZfinite : ∀ n, ∫⁻ ω, (Z n ω : ENNReal) ∂μ < ∞)
    (hZzero : Tendsto (fun n => ∫⁻ ω, (Z n ω : ENNReal) ∂μ) atTop (𝓝 0)) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ Z := by
  classical
  obtain ⟨N₁, hN₁⟩ := (ENNReal.tendsto_atTop_zero.mp hZzero) 1 (by norm_num)
  let S₁ : Ω → ENNReal := fun ω => ∑ k ∈ Finset.range N₁, (Z k ω : ENNReal)
  have hS₁meas : Measurable S₁ := Finset.measurable_sum _
    (fun k hk => (hZmeas k).coe_nnreal_ennreal)
  have hS₁integral : ∫⁻ ω, S₁ ω ∂μ =
      ∑ k ∈ Finset.range N₁, ∫⁻ ω, (Z k ω : ENNReal) ∂μ :=
    lintegral_finsetSum (Finset.range N₁)
      (fun k hk => (hZmeas k).coe_nnreal_ennreal)
  have hS₁finite : ∫⁻ ω, S₁ ω ∂μ < ∞ := by
    rw [hS₁integral]
    exact ENNReal.sum_lt_top.mpr (fun k hk => hZfinite k)
  have hZleS₁ : ∀ n, n < N₁ → ∀ ω, (Z n ω : ENNReal) ≤ S₁ ω := by
    intro n hn ω
    dsimp [S₁]
    exact Finset.single_le_sum (f := fun k => (Z k ω : ENNReal))
      (fun k hk => by positivity) (Finset.mem_range.mpr hn)
  refine ⟨⟨(∫⁻ ω, S₁ ω ∂μ) + 1, ENNReal.add_lt_top.mpr ⟨hS₁finite, by norm_num⟩, ?_⟩, ?_⟩
  · intro n
    by_cases hn : n < N₁
    · calc
        ∫⁻ ω, (Z n ω : ENNReal) ∂μ ≤ ∫⁻ ω, S₁ ω ∂μ := by
          apply lintegral_mono
          intro ω
          exact hZleS₁ n hn ω
        _ ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 := le_add_of_nonneg_right (by positivity)
    · exact (hN₁ n (le_of_not_gt hn)).trans (calc
        1 = 0 + 1 := by simp
        _ ≤ (∫⁻ ω, S₁ ω ∂μ) + 1 := by
          simp [add_comm])
  · intro ε hε
    let η : NNReal := ε / 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hZzero) (η : ENNReal)
      (ENNReal.coe_pos.mpr hη)
    let S : Ω → ENNReal := fun ω => ∑ k ∈ Finset.range N, (Z k ω : ENNReal)
    have hSmeas : Measurable S := Finset.measurable_sum _
      (fun k hk => (hZmeas k).coe_nnreal_ennreal)
    have hSintegral : ∫⁻ ω, S ω ∂μ =
        ∑ k ∈ Finset.range N, ∫⁻ ω, (Z k ω : ENNReal) ∂μ :=
      lintegral_finsetSum (Finset.range N)
        (fun k hk => (hZmeas k).coe_nnreal_ennreal)
    have hSfinite : ∫⁻ ω, S ω ∂μ < ∞ := by
      rw [hSintegral]
      exact ENNReal.sum_lt_top.mpr (fun k hk => hZfinite k)
    obtain ⟨δ₀, hδ₀, hSsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (μ := μ) (f := S) hSfinite.ne
      (ENNReal.coe_ne_zero.mpr hη.ne')
    let δ₁ := min δ₀ 1
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by norm_num)
    have hδ₁top : δ₁ ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hhalfTop : δ₁ / 2 ≠ ∞ := by
      apply ne_of_lt
      have hle : δ₁ / 2 ≤ 1 := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
        exact (min_le_right δ₀ 1).trans (by norm_num)
      exact lt_of_le_of_lt hle ENNReal.one_lt_top
    have hhalfLt : δ₁ / 2 < δ₁ := by
      apply (ENNReal.toReal_lt_toReal hhalfTop hδ₁top).mp
      rw [ENNReal.toReal_div]
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hpos := ENNReal.toReal_pos (ne_of_gt hδ₁) hδ₁top
      nlinarith
    let δ := δ₁ / 2
    have hδpos : 0 < δ := ENNReal.div_pos (ne_of_gt hδ₁) (by norm_num)
    refine ⟨δ, hδpos, ?_⟩
    intro A hA n
    let B := toMeasurable μ A
    have hAB : A ⊆ B := subset_toMeasurable μ A
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ A
    have hBμ : μ B = μ A := measure_toMeasurable A
    have hBsmall : μ B ≤ δ := by rw [hBμ]; exact hA
    have hBS : μ B < δ₀ := by
      exact lt_of_le_of_lt hBsmall (lt_of_lt_of_le hhalfLt (min_le_left δ₀ 1))
    have hSevent : ∫⁻ ω in B, S ω ∂μ < (η : ENNReal) :=
      hSsmall B hBS
    by_cases hn : n < N
    · have hpoint : ∀ ω, (Z n ω : ENNReal) ≤ S ω := by
        intro ω
        dsimp [S]
        exact Finset.single_le_sum (f := fun k => (Z k ω : ENNReal))
          (fun k hk => by positivity) (Finset.mem_range.mpr hn)
      have hmono : ProSto.Basics.uiEventMoment μ (Z n) A ≤
          ProSto.Basics.uiEventMoment μ (Z n) B := by
        unfold ProSto.Basics.uiEventMoment
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ A
        · have hωB := hAB hω
          simp [hω, hωB]
        · simp [hω]
      calc
        ProSto.Basics.uiEventMoment μ (Z n) A ≤ ProSto.Basics.uiEventMoment μ (Z n) B := hmono
        _ ≤ ∫⁻ ω in B, S ω ∂μ := by
          rw [show ProSto.Basics.uiEventMoment μ (Z n) B =
            ∫⁻ ω in B, (Z n ω : ENNReal) ∂μ from by
              unfold ProSto.Basics.uiEventMoment
              rw [show (fun ω => if ω ∈ B then (Z n ω : ENNReal) else 0) =
                B.indicator (fun ω => (Z n ω : ENNReal)) from by
                  funext ω
                  by_cases hω : ω ∈ B <;> simp [Set.indicator, hω]]
              exact lintegral_indicator hBm _]
          apply setLIntegral_mono hSmeas
          intro ω hω
          exact hpoint ω
        _ ≤ (η : ENNReal) := hSevent.le
        _ ≤ (ε : ENNReal) := by
          apply ENNReal.coe_le_coe.mpr
          dsimp [η]
          nlinarith [hε]
    · have htail : ∫⁻ ω, (Z n ω : ENNReal) ∂μ ≤ (η : ENNReal) :=
        hN n (le_of_not_gt hn)
      have hmono : ProSto.Basics.uiEventMoment μ (Z n) A ≤
          ∫⁻ ω, (Z n ω : ENNReal) ∂μ := by
        unfold ProSto.Basics.uiEventMoment
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ A <;> simp [hω]
      exact hmono.trans (htail.trans (by
        apply ENNReal.coe_le_coe.mpr
        dsimp [η]
        nlinarith [hε]))

end ProSto.Basics.CVduiLpErrorSequenceUI
