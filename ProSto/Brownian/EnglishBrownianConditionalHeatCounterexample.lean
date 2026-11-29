import ProSto.Brownian.EnglishBrownianConditionalHeatCompanion
import ProSto.Brownian.EnglishBrownianInitialModels

/-! Actual weak-English Brownian countermodel to the initial conditional heat
representation. The bounded Borel test is the indicator of {0}; B=W-W1 is an
actual weak-English Brownian process and B1=0 everywhere. All conditioning is
on σ(B0) on the original probability space, not on null singleton events.
Failure of this representation is not a claim that every scalar test fails
a differential equation. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishHeatSingletonTest (x : Fin 1 → ℝ) : ℝ :=
  ({0} : Set (Fin 1 → ℝ)).indicator (fun _ => 1) x

theorem englishHeatSingletonTest_measurable : Measurable englishHeatSingletonTest :=
  measurable_const.indicator (measurableSet_singleton 0)

theorem englishHeatSingletonTest_bounded (x : Fin 1 → ℝ) :
    ‖englishHeatSingletonTest x‖ ≤ 1 := by
  by_cases h : x=0 <;> simp [englishHeatSingletonTest,h]

theorem englishHeatSingletonTest_zero : englishHeatSingletonTest 0 = 1 := by
  simp [englishHeatSingletonTest]

theorem englishHeatSingletonTest_heat_average (t : ℝ≥0) (ht : 0<t) (x : Fin 1 → ℝ) :
    sourceBrownianHeatAverage t englishHeatSingletonTest x = 0 := by
  rw [sourceBrownianHeatAverage_density t ht]
  apply integral_eq_zero_of_ae
  have he : ∀ᵐ z : Fin 1 → ℝ ∂volume, z ≠ -x := by
    exact (ae_iff.mpr (by simp))
  filter_upwards [he] with z hz
  have hn : x+z ≠ 0 := by
    intro h
    apply hz
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)
  simp [englishHeatSingletonTest,hn]

theorem englishBrownianAnticipative_initial_conditional_singleton :
    (brownianSourceVectorProbability 1)[(fun ω =>
      englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) |
        sourceBrownianInitialSigma (englishBrownianAnticipative 1)] = fun _ => (1 : ℝ) := by
  have he : (fun ω => englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) =
      (fun _ => (1 : ℝ)) := by
    funext ω
    rw [englishBrownianAnticipative_time_one,englishHeatSingletonTest_zero]
  rw [he,condExp_const]
  exact ((englishBrownianAnticipative_isEnglish 1).measurable 0).comap_le

theorem englishBrownian_initial_conditional_heat_source_counterexample :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
    Measurable englishHeatSingletonTest ∧
    (∀ x, ‖englishHeatSingletonTest x‖ ≤ 1) ∧
    (∀ᵐ ω ∂brownianSourceVectorProbability 1,
      (brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)] ω = 1 ∧
      sourceBrownianHeatAverage 1 englishHeatSingletonTest
        (englishBrownianAnticipative 1 0 ω) = 0) ∧
    ¬ ((brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)] =ᵐ[brownianSourceVectorProbability 1]
      fun ω => sourceBrownianHeatAverage 1 englishHeatSingletonTest
        (englishBrownianAnticipative 1 0 ω)) := by
  refine ⟨englishBrownianAnticipative_isEnglish 1,englishHeatSingletonTest_measurable,
    englishHeatSingletonTest_bounded,?_,?_⟩
  · exact Filter.Eventually.of_forall fun ω => ⟨by
      rw [englishBrownianAnticipative_initial_conditional_singleton],
      englishHeatSingletonTest_heat_average 1 (by norm_num) _⟩
  · intro h
    have hh : ∀ᵐ ω ∂brownianSourceVectorProbability 1, (1 : ℝ)=0 := by
      filter_upwards [h] with ω hω
      simpa only [englishBrownianAnticipative_initial_conditional_singleton,
        englishHeatSingletonTest_heat_average 1 (by norm_num)] using hω
    have : (1 : ℝ)=0 := hh.exists.choose_spec
    norm_num at this

end ProSto.Brownian
