import ProSto.Conditioning.GaltonWatsonScalarCoordinateIid
import ProSto.Conditioning.GaltonWatsonHistoryIndependence

/-! A source-facing statement of the Galton–Watson model: unit initial
population, recursive generation sizes, iid offspring coordinates of common
law μ, and independence of each new row from the population history. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_source_model
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∀ ω : GaltonWatsonOffspringArray, galtonWatsonPopulation 0 ω = 1) ∧
      (∀ (n : ℕ) (ω : GaltonWatsonOffspringArray),
        galtonWatsonPopulation (n + 1) ω =
          ∑ k ∈ Finset.range (galtonWatsonPopulation n ω), ω n k) ∧
      (∀ p : ℕ × ℕ,
        HasLaw (fun ω : GaltonWatsonOffspringArray => ω p.1 p.2) μ
          (galtonWatsonOffspringArrayLaw μ)) ∧
      iIndepFun
        (fun p : ℕ × ℕ =>
          fun ω : GaltonWatsonOffspringArray => ω p.1 p.2)
        (galtonWatsonOffspringArrayLaw μ) ∧
      (∀ n : ℕ,
        Indep
          (MeasurableSpace.comap
            (fun ω : GaltonWatsonOffspringArray => ω n) inferInstance)
          (galtonWatsonHistorySigma n)
          (galtonWatsonOffspringArrayLaw μ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    rfl
  · intro n ω
    rfl
  · exact (galtonWatson_scalar_coordinates_iid μ).1
  · exact (galtonWatson_scalar_coordinates_iid μ).2
  · intro n
    exact galtonWatson_currentRow_independent_of_history μ n

end ProSto.Conditioning
