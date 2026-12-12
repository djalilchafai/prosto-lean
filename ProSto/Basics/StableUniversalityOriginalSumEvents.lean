import ProSto.Basics.StableUniversalityIidSingleEvent
import ProSto.Basics.StableUniversalityIidSmallSum

/-! Pointwise identities for the ACTUAL original walk on its low/single-atom
events. No change of process or common null-event convention is involved. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)

def stableUniversalityOriginalSum (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω

lemma stableUniversalityOriginalSum_zero (ω : Ω) : stableUniversalityOriginalSum X 0 ω=0 := by
  simp [stableUniversalityOriginalSum]

lemma stableUniversalityOriginalSum_no_large {k n : ℕ} {ω : Ω}
    (hω : ω∈stableUniversalityNoLargeEvent X k n) :
    stableUniversalityOriginalSum X n ω=stableUniversalitySmallSum X k n ω := by
  simp only [stableUniversalityOriginalSum,stableUniversalitySmallSum,Finset.sum_apply,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i hi
  exact (ite_eq_left (hω i hi)).symm

lemma stableUniversalityOriginalSum_single {k n : ℕ} (j : Fin n) {ω : Ω}
    (hω : ω∈stableUniversalitySingleEvent X k n j) :
    stableUniversalityOriginalSum X n ω=stableUniversalitySmallSum X k n ω+stableUniversalityAtom k := by
  have hh (i : Fin n) : X i.val ω=stableUniversalitySmall k (X i.val ω)+
      (if i=j then stableUniversalityAtom k else 0) := by
    have hi := hω i
    by_cases hij : i=j
    · simp only [hij,ite_true] at hi ⊢
      rw [hi]
      simp [stableUniversalitySmall,abs_of_pos (stableUniversalityAtom_pos k)]
    · simp only [hij,ite_false] at hi ⊢
      simp [stableUniversalitySmall,hi]
  calc
    _ = ∑ i : Fin n, X i.val ω := (Fin.sum_univ_eq_sum_range (fun i => X i ω) n).symm
    _ = ∑ i : Fin n, (stableUniversalitySmall k (X i.val ω)+(if i=j then stableUniversalityAtom k else 0)) :=
      Finset.sum_congr rfl (fun i _ => hh i)
    _ = (∑ i : Fin n, stableUniversalitySmall k (X i.val ω))+stableUniversalityAtom k := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => stableUniversalitySmall k (X i ω)) n]
      simp only [stableUniversalitySmallSum,Finset.sum_apply,Function.comp_def]

end ProSto.Basics
