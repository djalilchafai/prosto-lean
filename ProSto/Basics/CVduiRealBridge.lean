import ProSto.Basics.CVduiUIProbabilityCore

/-!
# Real-valued reading of the UI/probability split in `cvdui`

Source: `ch-rappels.tex`, lines 936–943. This module states the split for the
course's real-valued errors. Their absolute values are represented in Lean by
`‖Xₙ-X‖₊ : NNReal`; the threshold events and first moments are identified
explicitly with the corresponding real absolute-value expressions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiRealBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For the real errors `Xₙ-X`, uniform integrability and convergence in
probability imply convergence of their first absolute moments. The UI premise
is stated on the NNReal encoding of `|Xₙ-X|`, exactly the quantity integrated
by the epsilon–delta criterion. -/
theorem tendsto_integral_abs_real_error
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hDUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω - X ω‖₊))
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ENNReal) ∂μ)
      atTop (𝓝 0) := by
  have hDmeas : ∀ n, Measurable (fun ω => ‖Xn n ω - X ω‖₊) := by
    intro n
    exact measurable_nnnorm.comp ((hXnmeas n).sub hXmeas)
  have hprobNN : ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ ‖Xn n ω - X ω‖₊}) atTop (𝓝 0) := by
    intro ε hε
    have hεreal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    convert hprob (ε : ℝ) hεreal using 1 <;> ext n <;> congr 1
  exact ProSto.Basics.CVduiProbabilityToL1.tendsto_lintegral_zero_of_uniformAbsoluteContinuity_and_probability
      (μ := μ) (fun n ω => ‖Xn n ω - X ω‖₊) hDmeas hDUI hprobNN

end ProSto.Basics.CVduiRealBridge
