import ProSto.Appendices.SourceCountableProbabilityMeasures

/-!
# Actual optimal coupling on an original countable state space

Source: `ch-appendices.tex:vt` (v). The previously constructed source
three-case PMF coupling is made into an actual probability space, with
measurable coordinate random variables of the original prescribed laws.
Every competing pair on every probability space is compared through its
actual joint pushforward, including probability spaces that are incomplete.
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Appendices
universe u v
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourcePMF_disagreement (π : PMF (E × E)) :
    disagreementMass π = π.toMeasure {z | z.1 ≠ z.2} := by
  rw [π.toMeasure_apply (Set.to_countable _ |>.measurableSet)]
  simp only [disagreementMass, Set.indicator_apply, Set.mem_ofPred_eq]

/-- Taking an actual joint measure's coordinate laws commutes with its PMF
representation; no joint mass or marginal identity is supplied separately. -/
theorem sourcePMF_coupling (J : Measure (E × E)) [IsProbabilityMeasure J]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : J.map Prod.fst = μ) (hν : J.map Prod.snd = ν) :
    IsCountableCoupling μ.toPMF ν.toPMF J.toPMF := by
  constructor
  · apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map Prod.fst _ measurable_fst, Measure.toPMF_toMeasure, hμ,
      Measure.toPMF_toMeasure]
  · apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map Prod.snd _ measurable_snd, Measure.toPMF_toMeasure, hν,
      Measure.toPMF_toMeasure]

/-- The source minimum is attained by actual coordinate variables. Its
optimality quantifies over arbitrary original probability spaces and pairs. -/
theorem sourceTotalVariation_optimal_coupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ J : Measure (E × E), IsProbabilityMeasure J ∧
      J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧
      (J {z | z.1 ≠ z.2}).toReal = sourceTotalVariation μ ν ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Y : Ω → E), Measurable X → Measurable Y →
        P.map X = μ → P.map Y = ν →
        sourceTotalVariation μ ν ≤ (P {ω | X ω ≠ Y ω}).toReal := by
  obtain ⟨π, hπ, hmin, hleast⟩ := countableMinimalDisagreement_eq_DVT μ.toPMF ν.toPMF
  have hmin' : (disagreementMass π).toReal = sourceTotalVariation μ ν := by
    rw [sourceTotalVariation_eq_mass]
    exact hmin
  refine ⟨π.toMeasure, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [PMF.toMeasure_map Prod.fst _ measurable_fst, hπ.1, Measure.toPMF_toMeasure]
  · rw [PMF.toMeasure_map Prod.snd _ measurable_snd, hπ.2, Measure.toPMF_toMeasure]
  · rw [← sourcePMF_disagreement, hmin']
  · intro Ω _ P _ X Y hX hY hXlaw hYlaw
    let J : Measure (E × E) := P.map (fun ω => (X ω, Y ω))
    have hJμ : J.map Prod.fst = μ := by
      change (P.map (fun ω => (X ω, Y ω))).map Prod.fst = μ
      rw [Measure.map_map measurable_fst (hX.prodMk hY)]
      exact hXlaw
    have hJν : J.map Prod.snd = ν := by
      change (P.map (fun ω => (X ω, Y ω))).map Prod.snd = ν
      rw [Measure.map_map measurable_snd (hX.prodMk hY)]
      exact hYlaw
    have hh := hleast J.toPMF (sourcePMF_coupling J μ ν hJμ hJν)
    rw [hmin', sourcePMF_disagreement, Measure.toPMF_toMeasure] at hh
    have he : J {z | z.1 ≠ z.2} = P {ω | X ω ≠ Y ω} := by
      change (P.map (fun ω => (X ω, Y ω))) {z | z.1 ≠ z.2} = _
      rw [Measure.map_apply (hX.prodMk hY) (Set.to_countable _ |>.measurableSet)]
      rfl
    rwa [he] at hh

end ProSto.Appendices
