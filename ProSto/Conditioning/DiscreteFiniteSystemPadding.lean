import ProSto.Conditioning.DiscreteCompletedAtomEventAlgebra
import ProSto.Conditioning.DiscreteConditionalGeneratedSourceTheorem

/-! The finite-padding footnote, ch-conditionnement.tex208–210: a genuine
finite complete system embeds as a countable one by empty cells. Generated
sigma algebras, raw union/residual, measurability, disjointness and mass are
all preserved, including the empty finite index and empty original space. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def discreteFinitePadding {Ω : Type*} {m : ℕ} (B : Fin m → Set Ω) (n : ℕ) : Set Ω :=
  if h : n < m then B ⟨n,h⟩ else ∅

theorem discreteFinitePadding_on_index {Ω : Type*} {m : ℕ}
    (B : Fin m → Set Ω) (i : Fin m) : discreteFinitePadding B i = B i := by
  simp [discreteFinitePadding,i.prop]

theorem discreteFinitePadding_after {Ω : Type*} {m : ℕ}
    (B : Fin m → Set Ω) (n : ℕ) (hn : m ≤ n) : discreteFinitePadding B n=∅ := by
  simp [discreteFinitePadding,not_lt.mpr hn]

theorem discreteFinitePadding_iUnion {Ω : Type*} {m : ℕ} (B : Fin m → Set Ω) :
    (⋃ n, discreteFinitePadding B n) = ⋃ i : Fin m, B i := by
  ext ω
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    by_cases hnm : n < m
    · exact Set.mem_iUnion.mpr ⟨⟨n,hnm⟩,by simpa [discreteFinitePadding,hnm] using hn⟩
    · simp [discreteFinitePadding,hnm] at hn
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i,by simpa [discreteFinitePadding,i.prop] using hi⟩

theorem discreteFinitePadding_pairwise {Ω : Type*} {m : ℕ}
    (B : Fin m → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j)) :
    Pairwise fun n k => Disjoint (discreteFinitePadding B n) (discreteFinitePadding B k) := by
  intro n k hnk
  by_cases hn : n < m
  · by_cases hk : k < m
    · simp only [discreteFinitePadding,dite_eq_left hn,dite_eq_left hk]
      exact hD (fun h => hnk (congrArg Fin.val h))
    · simp [discreteFinitePadding,hk]
  · simp [discreteFinitePadding,hn]

theorem discreteFinitePadding_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (B : Fin m → Set Ω) (hB : ∀ i, MeasurableSet (B i)) (n : ℕ) :
    MeasurableSet (discreteFinitePadding B n) := by
  unfold discreteFinitePadding
  split
  · exact hB _
  · exact MeasurableSet.empty

theorem discreteFinitePadding_generateFrom {Ω : Type*} {m : ℕ} (B : Fin m → Set Ω) :
    MeasurableSpace.generateFrom (Set.range (discreteFinitePadding B)) =
      MeasurableSpace.generateFrom (Set.range B) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨n,rfl⟩
    unfold discreteFinitePadding
    split
    · exact MeasurableSpace.measurableSet_generateFrom ⟨_,rfl⟩
    · exact @MeasurableSet.empty Ω (MeasurableSpace.generateFrom (Set.range B))
  · apply MeasurableSpace.generateFrom_mono
    rintro A ⟨i,rfl⟩
    exact ⟨i,discreteFinitePadding_on_index B i⟩

theorem discreteFinitePadding_mass {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (B : Fin m → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∑' n, μ (discreteFinitePadding B n)) = ∑ i : Fin m, μ (B i) := by
  rw [← measure_iUnion (discreteFinitePadding_pairwise B hD) (discreteFinitePadding_measurable B hB),
    discreteFinitePadding_iUnion,measure_iUnion hD hB,tsum_fintype]

/-- The actual finite-system embedding has all source complete-system data;
the AE cover is derived from finite mass1, and the raw residual is preserved. -/
theorem discreteFinitePadding_complete_system {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Fin m → Set Ω)
    (hB : ∀ i, MeasurableSet (B i)) (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (hMass : (∑ i : Fin m, μ (B i))=1) :
    (∀ n, MeasurableSet (discreteFinitePadding B n)) ∧
    (Pairwise fun n k => Disjoint (discreteFinitePadding B n) (discreteFinitePadding B k)) ∧
    (∑' n, μ (discreteFinitePadding B n))=1 ∧
    (∀ᵐ ω ∂μ, ω ∈ ⋃ n, discreteFinitePadding B n) ∧
    (⋃ n, discreteFinitePadding B n)ᶜ = (⋃ i : Fin m, B i)ᶜ := by
  have hm := (discreteFinitePadding_mass μ B hB hD).trans hMass
  refine ⟨discreteFinitePadding_measurable B hB,discreteFinitePadding_pairwise B hD,hm,?_,?_⟩
  · exact discrete_system_complete_ae_cover μ _ (discreteFinitePadding_measurable B hB)
      (discreteFinitePadding_pairwise B hD) hm
  · rw [discreteFinitePadding_iUnion]

end ProSto.Conditioning
