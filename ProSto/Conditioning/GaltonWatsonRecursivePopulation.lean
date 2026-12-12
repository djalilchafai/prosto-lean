import ProSto.Conditioning.GaltonWatsonCanonicalIidRows
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! The actual Galton–Watson population recursion on the canonical iid-row
space. This module proves the source recursion and its measurability, without
assuming any conditional-mean identity. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

/-- The finite number of offspring contributed by the first `z` individuals
in one row. The row index `n` corresponds to source generation `n+1`. -/
def galtonWatsonRowPrefixSum (z n : ℕ) : GaltonWatsonOffspringArray → ℕ :=
  fun ω => ∑ k ∈ Finset.range z, ω n k

/-- Population process generated recursively by the actual iid offspring
array, starting from one ancestor. -/
noncomputable def galtonWatsonPopulation : ℕ → GaltonWatsonOffspringArray → ℕ
  | 0, _ => 1
  | n + 1, ω => galtonWatsonRowPrefixSum (galtonWatsonPopulation n ω) n ω

/-- For functions into the countable discrete measurable space ℕ, measurable
singleton fibers suffice. -/
theorem measurable_nat_of_measurable_fibers
    {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℕ)
    (hf : ∀ n, MeasurableSet {ω | f ω = n}) : Measurable f := by
  rw [measurable_iff_comap_le]
  rw [← MeasurableSpace.generateFrom_natGeneratingSequence ℕ]
  rw [MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s, hs, rfl⟩
  have hpre : f ⁻¹' s = ⋃ n ∈ s, {ω | f ω = n} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨f ω, h, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn
  rw [hpre]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hf n

theorem galtonWatsonRowPrefixSum_measurable (z n : ℕ) :
    Measurable (galtonWatsonRowPrefixSum z n) := by
  unfold galtonWatsonRowPrefixSum
  fun_prop

theorem galtonWatsonPopulation_measurable :
    ∀ n, Measurable (galtonWatsonPopulation n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      apply measurable_nat_of_measurable_fibers
      intro y
      have hfiber : {ω | galtonWatsonPopulation (n + 1) ω = y} =
          ⋃ z, {ω | galtonWatsonPopulation n ω = z} ∩
            {ω | galtonWatsonRowPrefixSum z n ω = y} := by
        ext ω
        simp [galtonWatsonPopulation, galtonWatsonRowPrefixSum]
      rw [hfiber]
      exact MeasurableSet.iUnion fun z =>
        (ih (measurableSet_singleton z)).inter
          (galtonWatsonRowPrefixSum_measurable z n (measurableSet_singleton y))

end ProSto.Conditioning
