import ProSto.Basics.StableUniversalityIidSingleEvent
import Mathlib.MeasureTheory.Measure.Real

/-! The disjoint union over actual possible positions of one positive atom.
Empty samples are retained; no Poisson/count distribution contract is used. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)

def stableUniversalityOneLargeEvent (k n : ℕ) : Set Ω := ⋃ j : Fin n, stableUniversalitySingleEvent X k n j

lemma stableUniversalitySingleEvent_disjoint (k n : ℕ) :
    _root_.Pairwise (fun j l : Fin n => Disjoint (stableUniversalitySingleEvent X k n j) (stableUniversalitySingleEvent X k n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro ω hj hl
  have h1 := hj j
  have h2 := hl j
  simp only [ite_true] at h1
  simp only [hjl,ite_false] at h2
  rw [h1,abs_of_pos (stableUniversalityAtom_pos k)] at h2
  exact (lt_irrefl _ h2)

lemma stableUniversalityOneLargeEvent_probability
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P) (k n : ℕ) :
    P.real (stableUniversalityOneLargeEvent X k n)=
      (n : ℝ)*(stableUniversalityWeight k/2)*(1-stableUniversalityTail k)^(n-1) := by
  rw [stableUniversalityOneLargeEvent,measureReal_iUnion_fintype
    (stableUniversalitySingleEvent_disjoint X k n) (stableUniversalitySingleEvent_measurable X hm k n)]
  simp_rw [stableUniversalitySingleEvent_probability P X hi hl]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end ProSto.Basics
