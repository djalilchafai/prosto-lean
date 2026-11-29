import ProSto.Conditioning.DiscretePartitionSourceIdentification
import Mathlib.Data.Set.Countable

/-! The raw countable-range reading of ch-conditionnement.tex218–222.
The partition is constructed from the observation's actual range, so repeated
values in a supplied enumeration need no injectivity assumption. No conclusion
about raw sigma-algebras is inferred from an almost-sure support statement. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceDiscreteObservationCode {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) (ω : Ω) : ℕ :=
  @Encodable.encode (Set.range Y) hY.toEncodable ⟨Y ω, ⟨ω, rfl⟩⟩

def sourceDiscreteObservationCell {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) (n : ℕ) : Set Ω :=
  {ω | sourceDiscreteObservationCode Y hY ω = n}

theorem sourceDiscreteObservationCode_eq_iff {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) (ω ω' : Ω) :
    sourceDiscreteObservationCode Y hY ω = sourceDiscreteObservationCode Y hY ω' ↔
      Y ω = Y ω' := by
  letI : Encodable (Set.range Y) := hY.toEncodable
  constructor
  · intro h
    exact congrArg Subtype.val (Encodable.encode_injective h)
  · intro h
    exact congrArg Encodable.encode (Subtype.ext h)

theorem sourceDiscreteObservationCell_pairwise {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) :
    Pairwise fun i j => Disjoint (sourceDiscreteObservationCell Y hY i)
      (sourceDiscreteObservationCell Y hY j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  exact hij (hi.symm.trans hj)

theorem sourceDiscreteObservationCell_cover {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) :
    (⋃ n, sourceDiscreteObservationCell Y hY n) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨sourceDiscreteObservationCode Y hY ω, rfl⟩

theorem sourceDiscreteObservationCell_fiber_or_empty {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) (n : ℕ) :
    sourceDiscreteObservationCell Y hY n = ∅ ∨
      ∃ ω₀, sourceDiscreteObservationCell Y hY n = Y ⁻¹' {Y ω₀} := by
  classical
  by_cases hn : ∃ ω, sourceDiscreteObservationCode Y hY ω = n
  · right
    refine ⟨hn.choose, ?_⟩
    ext ω
    change sourceDiscreteObservationCode Y hY ω = n ↔ Y ω = Y hn.choose
    constructor
    · intro h
      exact (sourceDiscreteObservationCode_eq_iff Y hY ω hn.choose).mp
        (h.trans hn.choose_spec.symm)
    · intro h
      exact ((sourceDiscreteObservationCode_eq_iff Y hY ω hn.choose).mpr h).trans
        hn.choose_spec
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact hn ⟨ω, hω⟩

theorem sourceDiscreteObservationCell_measurable {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) (n : ℕ) :
    MeasurableSet[MeasurableSpace.comap Y inferInstance]
      (sourceDiscreteObservationCell Y hY n) := by
  letI : Encodable (Set.range Y) := hY.toEncodable
  letI : Countable (Set.range Y) := hY.to_subtype
  have he : sourceDiscreteObservationCell Y hY n =
      ⋃ v : Set.range Y, ⋃ (_ : Encodable.encode v = n), Y ⁻¹' {v.val} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨Y ω, ⟨ω, rfl⟩⟩, h, rfl⟩
    · rintro ⟨v, hv, he⟩
      change Encodable.encode (⟨Y ω, ⟨ω, rfl⟩⟩ : Set.range Y) = n
      rw [show (⟨Y ω, ⟨ω, rfl⟩⟩ : Set.range Y) = v from Subtype.ext he]
      exact hv
  rw [he]
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro hv
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨{v.val}, measurableSet_singleton _, rfl⟩

theorem sourceDiscreteObservation_sigma {Ω : Type*} (Y : Ω → ℝ)
    (hY : (Set.range Y).Countable) :
    MeasurableSpace.comap Y inferInstance =
      MeasurableSpace.generateFrom (Set.range (sourceDiscreteObservationCell Y hY)) := by
  apply le_antisymm
  · have hm : Measurable[MeasurableSpace.generateFrom
        (Set.range (sourceDiscreteObservationCell Y hY))] Y := by
      apply (condisc_generated_partition_source_theorem _
        (sourceDiscreteObservationCell_pairwise Y hY) Y).mpr
      constructor
      · intro n ω ω' hω hω'
        exact (sourceDiscreteObservationCode_eq_iff Y hY ω ω').mp (hω.trans hω'.symm)
      · intro ω ω' hω hω'
        exact False.elim (hω (by rw [sourceDiscreteObservationCell_cover]; trivial))
    exact hm.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨n, rfl⟩
    exact sourceDiscreteObservationCell_measurable Y hY n

theorem sourceDiscreteObservation_probability_system {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hcount : (Set.range Y).Countable) :
    (∀ n, MeasurableSet (sourceDiscreteObservationCell Y hcount n)) ∧
      Pairwise (fun i j => Disjoint (sourceDiscreteObservationCell Y hcount i)
        (sourceDiscreteObservationCell Y hcount j)) ∧
      (∑' n, P (sourceDiscreteObservationCell Y hcount n)) = 1 ∧
      MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom
        (Set.range (sourceDiscreteObservationCell Y hcount)) := by
  have hm (n : ℕ) : MeasurableSet (sourceDiscreteObservationCell Y hcount n) :=
    hY.comap_le _ (sourceDiscreteObservationCell_measurable Y hcount n)
  refine ⟨hm, sourceDiscreteObservationCell_pairwise Y hcount, ?_,
    sourceDiscreteObservation_sigma Y hcount⟩
  rw [← measure_iUnion (sourceDiscreteObservationCell_pairwise Y hcount) hm,
    sourceDiscreteObservationCell_cover, measure_univ]

theorem sourceDiscreteObservation_countable_of_values {Ω : Type*} (Y : Ω → ℝ)
    (y : ℕ → ℝ) (hvalues : ∀ ω, ∃ n, Y ω = y n) : (Set.range Y).Countable := by
  apply (Set.countable_range y).mono
  rintro _ ⟨ω, rfl⟩
  obtain ⟨n, hn⟩ := hvalues ω
  exact ⟨n, hn.symm⟩

/-- Raw-valued observation form of the source prose. An enumeration may repeat
values; the resulting actual fibers are disjointized by the derived code. -/
theorem sourceDiscreteObservation_raw_values_system {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (y : ℕ → ℝ) (hvalues : ∀ ω, ∃ n, Y ω = y n) :
    ∃ B : ℕ → Set Ω,
      (∀ n, MeasurableSet (B n)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (⋃ n, B n) = Set.univ ∧ (∑' n, P (B n)) = 1 ∧
      MeasurableSpace.comap Y inferInstance = MeasurableSpace.generateFrom (Set.range B) ∧
      ∀ n, B n = ∅ ∨ ∃ ω₀, B n = Y ⁻¹' {Y ω₀} := by
  let hc := sourceDiscreteObservation_countable_of_values Y y hvalues
  obtain ⟨hm, hd, hp, hs⟩ := sourceDiscreteObservation_probability_system P Y hY hc
  exact ⟨sourceDiscreteObservationCell Y hc, hm, hd,
    sourceDiscreteObservationCell_cover Y hc, hp, hs,
    sourceDiscreteObservationCell_fiber_or_empty Y hc⟩

end ProSto.Conditioning
