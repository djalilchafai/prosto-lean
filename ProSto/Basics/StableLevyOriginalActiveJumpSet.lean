import ProSto.Basics.StableLevyOriginalBoundaryWindowProbability
import ProSto.Basics.StableLevyOriginalRareCountMoments

/-! The actual finite active-jump set uses original marks and their
(j+1)/n times. Its size is bounded by the actual rare count, and absence
of a boundary-window mark gives strict separation from terminal time. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
attribute [local instance] Classical.propDecidable

def stableLevyOriginalDeterministicJumpTime (n j : ℕ) : ℝ := ((j : ℝ)+1)/(n : ℝ)

def stableLevyOriginalActiveJumpSet {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ε : ℝ) (n k : ℕ) (T : ℝ) (ω : Ω) : Finset (Fin k) :=
  Finset.univ.filter (fun j => X j.val ω ∈ stableLevyLargeJumpEvent (a n) ε ∧
    stableLevyOriginalDeterministicJumpTime n j.val < T)

theorem stableLevyOriginalActiveJumpSet_card_le {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ε : ℝ) (n k : ℕ) (T : ℝ) (ω : Ω) :
    (stableLevyOriginalActiveJumpSet X a ε n k T ω).card ≤ stableLevyOriginalRareCount X a ε n k ω := by
  let R := Finset.univ.filter (fun j : Fin k => X j.val ω ∈ stableLevyLargeJumpEvent (a n) ε)
  have hsubset : stableLevyOriginalActiveJumpSet X a ε n k T ω ⊆ R := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
  apply (Finset.card_le_card hsubset).trans_eq
  simp only [R,Finset.card_filter,stableLevyOriginalRareCount,stableLevyOriginalRareIndicator,Set.indicator_apply]

theorem stableLevyOriginal_boundary_gap {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ε : ℝ) (n : ℕ) (hn : 0 < n) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (ω : Ω) (hbad : ω ∉ stableLevyOriginalFiniteWindowBadEvent X a ε n
      (stableLevyOriginalBoundaryIndexWindow n T δ))
    (j : ℕ) (hj : X j ω ∈ stableLevyLargeJumpEvent (a n) ε) :
    δ < |stableLevyOriginalDeterministicJumpTime n j-T| := by
  apply lt_of_not_ge
  intro hgap
  exact hbad ⟨j,stableLevyOriginalBoundaryIndexWindow_contains n hn T δ hT hδ j hgap,hj⟩

end ProSto.Basics
