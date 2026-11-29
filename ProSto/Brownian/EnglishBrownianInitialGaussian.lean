import ProSto.Brownian.EnglishBrownianInitialDefinitions
import ProSto.Brownian.BmFourierLaplaceGaussianTests
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! Correct Gaussian-process statement: the centered process, without any
Gaussianity or independence premise on the original initial variable. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsEnglishSourceBrownian.center_isGaussianProcess
    (hB : IsEnglishSourceBrownian d P B) :
    IsGaussianProcess (sourceCenteredProcess B) P := by
  have hc := hB.center
  apply hc.hasIndepIncrements.isGaussianProcess
  · intro t
    have hl := hB.increment_law 0 t bot_le
    simp only [tsub_zero] at hl
    exact hl.hasGaussianLaw
  · exact Filter.Eventually.of_forall (fun ω => sub_self (B 0 ω))

theorem IsEnglishSourceBrownian.center_isFrench
    (hB : IsEnglishSourceBrownian d P B) :
    IsFrenchSourceBrownian d P (sourceCenteredProcess B) := by
  refine ⟨hB.center, ?_⟩
  intro n u
  have he : sourceCenteredProcess B 0 = fun _ => (0 : Fin d → ℝ) := by
    funext ω
    exact sub_self _
  rw [he]
  exact indepFun_const_left _ _

theorem frenchBrownian_strong_centering_iff
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) :
    IsFrenchSourceBrownian d P B ↔
      IsFrenchSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω, sourceCenteredProcess B 0 ω = 0) ∧ SourceInitialCenteredIndependent P B := by
  constructor
  · intro h
    exact ⟨h.toIsEnglishSourceBrownian.center_isFrench,fun ω => sub_self _,h.initial_independent⟩
  · rintro ⟨h,h0,hi⟩
    exact (frenchBrownian_centering_iff B hm).mpr ⟨h.toIsEnglishSourceBrownian,h0,hi⟩
end ProSto.Brownian
