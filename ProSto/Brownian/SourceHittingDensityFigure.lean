import ProSto.Brownian.SourceLevelHitLevyDensity
import ProSto.Brownian.HittingLawRemarksMode

/-! Figure bmta and its mode caption in the French Brownian chapter,
lines 793–794. The active figure plots level one, on [0.03,4]. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- The caption's density, on the original Brownian space, together with its
unique maximizer for every positive target level. -/
theorem IsFrenchSourceBrownian.first_hit_density_figure_caption
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hc : BrownianCompleteFiltration P F) (a : ℝ) (ha : 0 < a) :
    let T := fun ω => ⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)
    P.map T = (volume.withDensity (brownianLevyDensity a)).map ENNReal.ofReal ∧
      ∀ t : ℝ, t ≠ a ^ 2 / 3 →
        brownianLevyDensityReal a t < brownianLevyDensityReal a (a ^ 2 / 3) := by
  constructor
  · have h := (hB.first_hit_levy_density h0 F hc a ha).1
    have hf : (fun t : ℝ => if 0 < t then
        ENNReal.ofReal (a / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-(a ^ 2) / (2 * t)))
        else 0) = brownianLevyDensity a := by
      funext t
      by_cases ht : 0 < t <;> simp [brownianLevyDensity, brownianLevyDensityReal, ht, abs_of_pos ha]
    rw [hf] at h
    exact h
  · exact brownianLevyDensityReal_unique_mode a ha.ne'

/-- The level-one curve actually plotted in bmta agrees with the analytic
density throughout the displayed domain. Its unique maximizer is the marked
point 1/3, between samples 381 and 382 on the zero-indexed 5000-point grid. -/
theorem first_hit_density_figure_level_one :
    let curve := fun t : ℝ => 1 / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-1 / (2 * t))
    let grid := fun i : ℕ => (3 / 100 : ℝ) + (i : ℝ) * (4 - 3 / 100) / 4999
    (∀ t ∈ Icc (3 / 100 : ℝ) 4, curve t = brownianLevyDensityReal 1 t) ∧
      1 / 3 ∈ Icc (3 / 100 : ℝ) 4 ∧
      (∀ t ∈ Icc (3 / 100 : ℝ) 4, t ≠ 1 / 3 → curve t < curve (1 / 3)) ∧
      grid 381 < 1 / 3 ∧ 1 / 3 < grid 382 := by
  let curve := fun t : ℝ => 1 / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-1 / (2 * t))
  have he (t : ℝ) (ht : t ∈ Icc (3 / 100 : ℝ) 4) : curve t = brownianLevyDensityReal 1 t := by
    have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 100) ht.1
    simp [curve, brownianLevyDensityReal, hp]
  have hm : 1 / 3 ∈ Icc (3 / 100 : ℝ) 4 := by constructor <;> norm_num
  refine ⟨he, hm, ?_, by norm_num, by norm_num⟩
  intro t ht hne
  change curve t < curve (1 / 3)
  rw [he t ht, he _ hm]
  simpa only [one_pow] using
    brownianLevyDensityReal_unique_mode 1 one_ne_zero t (by simpa only [one_pow] using hne)

end ProSto.Brownian
