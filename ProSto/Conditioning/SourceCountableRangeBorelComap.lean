import ProSto.Conditioning.SourceCountableRangeFibersGenerateSigma

/-! For a countably-valued measurable variable, the Borel sigma-algebra pulled
back by the variable agrees with the full partition sigma-algebra. This
identifies the source `σ(Y)` interface in `ch-conditionnement.tex:claim-207-58`.
-/

open MeasureTheory Set

namespace ProSto.Conditioning

/-- On a countable range, Borel measurability and measurability for all
subsets of the codomain induce the same sigma-algebra on the source space. -/
theorem source_countableRange_comap_top_eq_borel
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (Y : Ω → E) (hY : (Set.range Y).Countable) :
    MeasurableSpace.comap Y ⊤ = MeasurableSpace.comap Y inferInstance := by
  apply le_antisymm
  · intro A hA
    obtain ⟨s, _hs, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hsmall : (s ∩ Set.range Y).Countable := hY.mono (by
      intro y hy
      exact hy.2)
    have hsmallMeas : MeasurableSet (s ∩ Set.range Y) := hsmall.measurableSet
    refine MeasurableSpace.measurableSet_comap.mpr ⟨s ∩ Set.range Y, hsmallMeas, ?_⟩
    ext ω
    change Y ω ∈ s ∧ Y ω ∈ Set.range Y ↔ Y ω ∈ s
    constructor
    · rintro ⟨hω, _⟩
      exact hω
    · intro hω
      exact ⟨hω, ⟨ω, rfl⟩⟩
  · exact MeasurableSpace.comap_mono le_top

/-- The level sets of a countably-valued variable generate its actual
source sigma-algebra `σ(Y)`. -/
theorem source_countableRange_fibers_generate_sigma
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (Y : Ω → E) (hY : (Set.range Y).Countable) :
    MeasurableSpace.generateFrom
        (Set.range fun y : {v : E // v ∈ Set.range Y} => Y ⁻¹' ({(y : E)} : Set E)) =
      MeasurableSpace.comap Y inferInstance := by
  rw [source_countableRange_fibers_generate_comap Y hY,
    source_countableRange_comap_top_eq_borel Y hY]

end ProSto.Conditioning
