import ProSto.Brownian.BrownianSourceVectorFiltered

/-! Original `bm` (1616–1651), achieved scope: actual Brownian existence in
every finite dimension and simultaneous local scalar Hölder exponents gamma
in (0,1/2), with the printed Hilbert-series/unit-copy-juxtaposition/kolcon
argument. The critical 1/2 exclusion is not claimed: its printed proof invokes
the later LLI, which is a separate source result. Thus this is explicitly a
source stage, not full coverage of the original corollary. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- Actual probability spaces, filtrations and source Brownian processes for
all dimensions; no supplied Brownian model is a hypothesis. -/
theorem bm_source_all_dimensions_exist (d : ℕ) :
    ∃ P : Measure (BrownianSourceVectorSample d), IsProbabilityMeasure P ∧
      ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianSourceVectorSample d)),
        ∃ B : ℝ≥0 → BrownianSourceVectorSample d → Fin d → ℝ,
          IsSourceFilteredBrownian d P F B :=
  ⟨brownianSourceVectorProbability d, inferInstance, brownianSourceVectorFiltration d,
    brownianSourceVectorModel d, brownian_source_vector_model d⟩

/-- The scalar model used for the source's simultaneous subcritical regularity. -/
theorem bm_source_scalar_exists_with_subcritical_holder :
    IsBrownianReal brownianSourceScalarModel preBrownianNormalProduct ∧
      (∀ᵐ ω ∂preBrownianNormalProduct, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < 1/2 →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          edist (brownianSourceScalarModel s ω) (brownianSourceScalarModel t ω) ≤ C*edist s t^γ) :=
  ⟨brownianSourceScalarModel_isBrownian, brownianSourceScalarModel_all_subcritical_holder⟩

end ProSto.Brownian
