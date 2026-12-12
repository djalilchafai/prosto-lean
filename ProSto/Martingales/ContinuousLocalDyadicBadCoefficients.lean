import ProSto.Martingales.ContinuousLocalDyadicCoefficientOscillation
import ProSto.Martingales.ContinuousLocalEventProbabilityLimit

/-! Actual countable bad-coefficient events. Their measurability comes from
original fixed-time measurability, and their probabilities vanish by actual
AE path continuity. No modulus or probability-limit contract is assumed. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_dyadicBadCoefficients {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (T : ℕ) (ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j i : ℕ, i < T*(2 : ℕ)^(n+j) ∧ ε <
    |M (continuousLocal_physicalDyadicTime (n+j) i) ω-
      M (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^j)) ω|}

lemma continuousLocal_dyadicBadCoefficients_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t)) (T : ℕ) (ε : ℝ) (n : ℕ) :
    MeasurableSet (continuousLocal_dyadicBadCoefficients M T ε n) := by
  unfold continuousLocal_dyadicBadCoefficients
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i < T*(2 : ℕ)^(n+j)
  · simpa only [hi,true_and,Pi.sub_apply] using measurableSet_lt measurable_const
      (((hm _).sub (hm _)).abs)
  · simp only [hi,false_and,ofPred_false]
    exact MeasurableSet.empty

 theorem continuousLocal_dyadicBadCoefficients_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (M t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P (continuousLocal_dyadicBadCoefficients M T ε n)) atTop (𝓝 0) := by
  apply continuousLocal_event_probability_zero P _
    (continuousLocal_dyadicBadCoefficients_measurable M hm T ε)
  filter_upwards [hc] with ω hω
  have he := continuousLocal_physicalDyadic_coefficients_vanish (fun t => M t ω) T hω.continuousOn ε hε
  filter_upwards [he] with n hn
  rintro ⟨j,i,hi,hbad⟩
  exact (not_lt_of_ge (hn j i hi)) hbad

end
end ProSto.Martingales
