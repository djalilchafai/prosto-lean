import ProSto.Gaussian.GaussianExerciseMomentsScalar

/-! Reflection symmetry and vanishing odd moments from `ch-gaussiennes.tex`,
lines 542–544. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- A standard normal variable and its reflection have the same law on the
original space. Each odd power is integrable and has expectation zero. -/
theorem standard_normal_reflection_and_odd_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.map (fun ω => -Z ω) = P.map Z ∧
      ∀ n : ℕ, Integrable (fun ω => (Z ω) ^ (2 * n + 1)) P ∧
        (∫ ω, (Z ω) ^ (2 * n + 1) ∂P) = 0 := by
  have reflect : HasLaw (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg.aemeasurable, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hneg := reflect.comp hZ
  refine ⟨hneg.map_eq.trans hZ.map_eq.symm, ?_⟩
  intro n
  have hf := gaussianExerciseMoments_integrable 0 1 (2 * n + 1)
  refine ⟨hZ.integrable_comp hf, ?_⟩
  have h := (hneg.integral_comp hf.aestronglyMeasurable).trans
    (hZ.integral_comp hf.aestronglyMeasurable).symm
  change (∫ ω, (-Z ω) ^ (2 * n + 1) ∂P) = (∫ ω, Z ω ^ (2 * n + 1) ∂P) at h
  have hp (x : ℝ) : (-x) ^ (2 * n + 1) = -x ^ (2 * n + 1) := by
    simp [pow_succ, pow_mul]
  simp only [hp, integral_neg] at h
  linarith

end ProSto.Gaussian
