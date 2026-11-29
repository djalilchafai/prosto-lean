import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Finite disjoint-event maximal estimate used in the moment-free
independent-increment path boundedness argument. All terms are actual
probabilities; no random-walk maximal inequality is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_disjoint_defect_maximal_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (A C : ι → Set Ω) (B : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hi : ∀ i, IndepSet (A i) (C i) P)
    (hsub : ∀ i, A i ⊆ B ∪ C i) (δ : ℝ) (hδ : ∀ i, P.real (C i) ≤ δ) :
    (1-δ)*P.real (⋃ i, A i) ≤ P.real B := by
  let G : ι → Set Ω := fun i => A i ∩ (C i)ᶜ
  have hG (i : ι) : MeasurableSet (G i) := (hA i).inter (hC i).compl
  have hdG : Pairwise (fun i j => Disjoint (G i) (G j)) :=
    fun i j hij => (hd hij).mono inter_subset_left inter_subset_left
  have hGB : (⋃ i, G i) ⊆ B := by
    intro ω hω
    rcases mem_iUnion.mp hω with ⟨i,hiω⟩
    exact (hsub i hiω.1).resolve_right hiω.2
  have hbound (i : ι) : (1-δ)*P.real (A i) ≤ P.real (G i) := by
    have he : G i = A i \ (A i ∩ C i) := by ext ω;simp [G]
    have hprod : P.real (A i ∩ C i) = P.real (A i)*P.real (C i) := by
      simp only [measureReal_def,(hi i).measure_inter_eq_mul,ENNReal.toReal_mul]
    rw [he,measureReal_sdiff inter_subset_left ((hA i).inter (hC i)),hprod]
    have hm := mul_le_mul_of_nonneg_left (hδ i) (measureReal_nonneg (μ := P) (s := A i))
    nlinarith
  calc
    _ = ∑ i, (1-δ)*P.real (A i) := by rw [measureReal_iUnion_fintype hd hA,Finset.mul_sum]
    _ ≤ ∑ i, P.real (G i) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = P.real (⋃ i, G i) := (measureReal_iUnion_fintype hdG hG).symm
    _ ≤ _ := measureReal_mono hGB

end ProSto.Basics
