import ProSto.Basics.StableLevyJumpSecondMoment

/-! The actual asymmetric power-law jump measure satisfies the Lévy
integrability condition. No limiting law or process is a hypothesis. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJumpMeasure_levy_integrability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂stableLevyJumpMeasure α p) < ⊤ := by
  let ν := stableLevyJumpMeasure α p
  let A := Ioo (-1 : ℝ) 1
  let C := {x : ℝ | (1/2 : ℝ) < |x|}
  have hA : MeasurableSet A := measurableSet_Ioo
  have hC : MeasurableSet C := by dsimp [C]; measurability
  have hb (x : ℝ) : ENNReal.ofReal (min 1 (x^2)) ≤
      A.indicator (fun x : ℝ => ENNReal.ofReal (x^2)) x +
      C.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add
    · have hc : x ∈ C := by
        change ¬(-1 < x ∧ x < 1) at hx
        change (1/2 : ℝ) < |x|
        rw [lt_abs]
        by_cases h : x < 1
        · right
          have : x ≤ -1 := le_of_not_gt (fun h' => hx ⟨h',h⟩)
          linarith
        · left
          linarith [le_of_not_gt h]
      rw [Set.indicator_of_notMem hx,Set.indicator_of_mem hc,zero_add]
      simpa using ENNReal.ofReal_le_ofReal (min_le_left (1 : ℝ) (x^2))
  have hI := lintegral_mono hb (μ := ν)
  have hm : Measurable (A.indicator (fun x : ℝ => ENNReal.ofReal (x^2))) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (x^2))).indicator hA
  rw [lintegral_add_left hm,lintegral_indicator hA,lintegral_indicator hC,
    lintegral_const,Measure.restrict_apply_univ,one_mul] at hI
  apply lt_of_le_of_lt hI
  apply ENNReal.add_lt_top.mpr
  constructor
  · change (∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (x^2) ∂stableLevyJumpMeasure α p) < ⊤
    rw [stableLevyJumpMeasure_small_second_moment α p 1 hα hα2 hp0 hp1 (by norm_num)]
    exact ENNReal.ofReal_lt_top
  · exact stableLevyJumpMeasure_outside_finite α p (1/2) hα hp0 hp1 (by norm_num)

end ProSto.Basics
