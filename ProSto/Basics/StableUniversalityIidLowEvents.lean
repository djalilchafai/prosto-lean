import Mathlib.Probability.HasLaw
import ProSto.Basics.StableUniversalityLowAtomProbability
import Mathlib.Probability.Independence.Basic

/-! Exact finite independent-event probabilities on any original iid space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)

def stableUniversalityNoLargeEvent (k n : ℕ) : Set Ω :=
  {ω | ∀ i ∈ Finset.range n, |X i ω|<stableUniversalityAtom k}

include hi hl in
lemma stableUniversalityNoLargeEvent_probability (k n : ℕ) :
    P.real (stableUniversalityNoLargeEvent X k n)=(1-stableUniversalityTail k)^n := by
  have he := hi.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => {x : ℝ | |x|<stableUniversalityAtom k})
    (fun _ _ => stableUniversalityLow_measurable k)
  have he' := congrArg ENNReal.toReal he
  have ht (i : ℕ) : P.real (X i ⁻¹' {x : ℝ | |x|<stableUniversalityAtom k})=1-stableUniversalityTail k :=
    ((hl i).measureReal_eq (stableUniversalityLow_measurable k)).trans
      (stableUniversalityLacunaryLaw_low_probability k)
  simp only [ENNReal.toReal_prod,←measureReal_def,ht] at he'
  have hset : (⋂ i ∈ Finset.range n, X i ⁻¹' {x : ℝ | |x|<stableUniversalityAtom k})=
      stableUniversalityNoLargeEvent X k n := by
    ext ω
    simp [stableUniversalityNoLargeEvent]
  rw [hset] at he'
  simpa only [Finset.prod_const,Finset.card_range] using he'

end ProSto.Basics
