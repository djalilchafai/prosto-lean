import Mathlib.Probability.BrownianMotion.Basic

/-!
# Independence of a finite shifted Brownian vector from the past

Source: `ch-brownien.tex`, proof of `bmprop` (i), lines 623–629. The course
uses that the vector `(B_{tᵢ} - B_ε)ᵢ` is independent of `𝔽_ε`. Mathlib's
`IsPreBrownianReal.indepFun_shift` gives the corresponding independence of the
whole shifted process from the restricted past path. This module evaluates the
shifted process at the finitely many times `tᵢ - ε` and transfers independence
from the past path to an event measurable in its generated sigma-algebra.

The result supplies the event/vector independence interface used by the
multi-time DCT module. Identifying a course filtration with this natural past
sigma-algebra (and obtaining `A ∈ 𝔽_{0+}`) is left explicit.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The path of a Brownian motion restricted to the times at most `ε`. -/
def brownianPastPath {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (ε : ℝ≥0) (ω : Ω) (t : Set.Iic ε) : ℝ := B t ω

/-- The shifted process evaluated at finitely many offsets is independent of
any event measurable with respect to the Brownian past through `ε`. -/
theorem brownian_shiftedVector_indep_pastEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ε : ℝ≥0) {k : ℕ} (times : Fin k → ℝ≥0)
    (hεLess : ∀ i, ε < times i)
    (A : Set Ω)
    (hA : MeasurableSet[
      MeasurableSpace.comap (brownianPastPath (B := B) ε) inferInstance] A) :
    (A.indicator (fun _ : Ω => (1 : ℝ))) ⟂ᵢ[P]
      (fun ω i => B (times i) ω - B ε ω) := by
  let hPre := hB.toIsPreBrownianReal
  obtain ⟨S, hS, hPreimage⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let past : Ω → Set.Iic ε → ℝ := brownianPastPath (B := B) ε
  let shiftedPath : Ω → ℝ≥0 → ℝ := fun ω t => B (ε + t) ω - B ε ω
  let evalVector : (ℝ≥0 → ℝ) → Fin k → ℝ :=
    fun x i => x (times i - ε)
  let pastIndicator : (Set.Iic ε → ℝ) → ℝ :=
    S.indicator (fun _ => (1 : ℝ))
  have hEvalVector : Measurable evalVector := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hPastIndicator : Measurable pastIndicator := by
    exact measurable_const.indicator hS
  have hShiftIndep := (hPre.indepFun_shift ε).comp hEvalVector hPastIndicator
  have hEventIndicator :
      A.indicator (fun _ : Ω => (1 : ℝ)) = pastIndicator ∘ past := by
    funext ω
    have hAeq : A = past ⁻¹' S := by
      simpa [past] using hPreimage.symm
    have hmem : ω ∈ A ↔ past ω ∈ S := by
      rw [hAeq]
      simp
    by_cases hω : ω ∈ A
    · have hSω := hmem.mp hω
      simp [Set.indicator, pastIndicator, hω, hSω]
    · have hSω : past ω ∉ S := fun h => hω (hmem.mpr h)
      simp [Set.indicator, pastIndicator, hω, hSω]
  have hShiftVector :
      (fun ω i => B (times i) ω - B ε ω) = evalVector ∘ shiftedPath := by
    funext ω i
    have htime : ε + (times i - ε) = times i :=
      add_tsub_cancel_of_le (hεLess i).le
    simp [evalVector, shiftedPath, htime]
  have hShiftIndep' :
      IndepFun (evalVector ∘ shiftedPath) (pastIndicator ∘ past) P := by
    change IndepFun
      (fun ω => evalVector (fun t => B (ε + t) ω - B ε ω))
      (fun ω => pastIndicator (fun t : Set.Iic ε => B t ω)) P
    exact hShiftIndep
  simpa [hEventIndicator, hShiftVector, Function.comp_def] using hShiftIndep'.symm

end ProSto.Brownian
