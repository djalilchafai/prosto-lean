import ProSto.Basics.StableLevyMeasureTails

/-! Derived two-sided small-jump moments of the asymmetric candidate Lévy
measure. These are prerequisites, not a stable convergence theorem. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyPositiveMeasure_symmetric_small_second_moment (α c r : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hr : 0 < r) :
    (∫⁻ x in Ioo (-r) r, ENNReal.ofReal (x^2) ∂stableLevyPositiveMeasure α c) =
      ENNReal.ofReal ((α*c/(2-α))*r^(2-α)) := by
  have hs : Ioo (-r) r =ᵐ[stableLevyPositiveMeasure α c] Ioo 0 r := by
    have ha : ∀ᵐ x ∂stableLevyPositiveMeasure α c, x ∉ Iic (0 : ℝ) :=
      ae_iff.mpr (by
        have he : {x : ℝ | ¬ x ∉ Iic (0 : ℝ)} = Iic 0 := by ext x; simp
        rw [he]
        exact stableLevyPositiveMeasure_nonpositive_zero α c)
    filter_upwards [ha] with x hx
    have hx0 : 0 < x := lt_of_not_ge hx
    apply propext
    simp only [mem_Ioo]
    constructor
    · intro h
      exact ⟨hx0,h.2⟩
    · intro h
      exact ⟨by linarith,h.2⟩
  rw [setLIntegral_congr hs]
  exact stableLevyPositiveMeasure_small_second_moment α c r hα hα2 hc hr

theorem stableLevyJumpMeasure_small_second_moment (α p r : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r) :
    (∫⁻ x in Ioo (-r) r, ENNReal.ofReal (x^2) ∂stableLevyJumpMeasure α p) =
      ENNReal.ofReal ((α/(2-α))*r^(2-α)) := by
  have he : (fun x : ℝ => -x) ⁻¹' Ioo (-r) r = Ioo (-r) r := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [stableLevyJumpMeasure,Measure.restrict_add,lintegral_add_measure,
    setLIntegral_map measurableSet_Ioo (by fun_prop) measurable_neg,he]
  simp only [neg_sq]
  rw [stableLevyPositiveMeasure_symmetric_small_second_moment α p r hα hα2 hp0 hr,
    stableLevyPositiveMeasure_symmetric_small_second_moment α (1-p) r hα hα2
      (sub_nonneg.mpr hp1) hr,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ProSto.Basics
