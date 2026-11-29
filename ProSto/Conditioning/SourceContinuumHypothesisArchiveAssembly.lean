import ProSto.Conditioning.SourceContinuumHypothesisArchiveBasics
import ProSto.Conditioning.SourceRealObservationCountablyGenerated
import ProSto.Conditioning.SourceCountablyGeneratedRealCoding
import ProSto.Conditioning.SourceCountableGenerationExplicitFormulas
import ProSto.Conditioning.SourceCountablyGeneratedCardinalBound
import ProSto.Conditioning.SourceCantorSetLebesgueNull

/-! Source occurrence `ch-conditionnement.tex:claim-669-130`, lines 669–712.
This assembly records the formalized cardinal and measurable-space content of
the commented archive. The historical Gödel–Cohen relative-independence
assertion is a separate metatheoretic obligation and is not asserted here. -/

open MeasureTheory Cardinal

namespace ProSto.Conditioning
universe u

/-- Source-facing assembly of the continuum-cardinality facts, the real coding
of countably generated σ-algebras, and the completion/power-set
counterexamples. -/
theorem source_continuumArchive_formalized_components :
    (#ℝ = Cardinal.continuum.{0}) ∧
    (#(Set ℕ) = Cardinal.continuum.{0}) ∧
    (#(Set {x : ℝ // x ∈ cantorSet}) > Cardinal.continuum.{0}) ∧
    (sourceContinuumHypothesis ↔
      ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
        κ ≤ Cardinal.continuum.{0} →
        κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum.{0}) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ω → ℝ),
      @MeasurableSpace.CountablyGenerated Ω
        (MeasurableSpace.comap X (borel ℝ))) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ω → ℝ),
      MeasurableSpace.comap X (borel ℝ) =
        MeasurableSpace.generateFrom
          (Set.range fun q : ℚ => X ⁻¹' Set.Iic (q : ℝ))) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω]
      [MeasurableSpace.CountablyGenerated Ω],
      MeasurableSpace.comap (source_marczewskiRealCode Ω) (borel ℝ) =
        ‹MeasurableSpace Ω›) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (B : ℕ → Set Ω),
      MeasurableSpace.generateFrom (Set.range B) = ‹MeasurableSpace Ω› →
      MeasurableSpace.comap (source_sequence_marczewskiCode B) (borel ℝ) =
        ‹MeasurableSpace Ω›) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω]
      [MeasurableSpace.CountablyGenerated Ω],
      #{s : Set Ω | MeasurableSet s} ≤ Cardinal.continuum.{u}) ∧
    (¬ MeasurableSpace.CountablyGenerated
      (NullMeasurableSpace ℝ volume)) ∧
    (¬ @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1)
      source_unitIntervalLebesgueCompletion) ∧
    (¬ @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1) ⊤) := by
  refine ⟨source_continuum_eq_real_cardinality,
    source_powerset_nat_cardinality_eq_continuum,
    source_cantorSet_powerSet_cardinal_gt_continuum,
    source_continuumHypothesis_iff_no_intermediate_cardinal,
    ?_, ?_, ?_, ?_, ?_, source_realLebesgueCompletion_not_countablyGenerated,
    source_unitIntervalLebesgueCompletion_not_countablyGenerated,
    source_unitIntervalPowerSet_not_countablyGenerated⟩
  · intro Ω inst X
    exact source_real_observation_comap_countablyGenerated X
  · intro Ω inst X
    exact source_realObservation_borelComap_eq_rationalSublevels X
  · intro Ω inst hgen
    exact source_countablyGenerated_eq_comap_marczewskiRealCode Ω
  · intro Ω inst B hgen
    exact source_arbitraryGenerator_marczewskiCode_generates B hgen
  · intro Ω inst hgen
    exact source_countablyGenerated_measurableSets_cardinal_le_continuum Ω

end ProSto.Conditioning
