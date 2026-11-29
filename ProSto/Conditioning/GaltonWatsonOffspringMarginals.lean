import ProSto.Conditioning.GaltonWatsonCanonicalIidRows

/-! Marginal-law bridge exposing the common offspring law μ at scalar array
coordinates in the canonical nested product model. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_scalar_coordinate_law
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n k : ℕ) :
    Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k)
      (galtonWatsonOffspringArrayLaw μ) = μ := by
  letI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  letI : IsProbabilityMeasure (galtonWatsonOffspringArrayLaw μ) :=
    galtonWatson_arrayLaw_probability μ
  have houter : Measure.map (fun ω : GaltonWatsonOffspringArray => ω n)
      (galtonWatsonOffspringArrayLaw μ) = galtonWatsonOffspringRowLaw μ := by
    change Measure.map (fun ω : GaltonWatsonOffspringArray => ω n)
      (Measure.infinitePi (fun _ : ℕ => galtonWatsonOffspringRowLaw μ)) = _
    exact Measure.infinitePi_map_eval (fun _ : ℕ => galtonWatsonOffspringRowLaw μ) n
  have hinner : Measure.map (fun row : ℕ → ℕ => row k)
      (galtonWatsonOffspringRowLaw μ) = μ := by
    change Measure.map (fun row : ℕ → ℕ => row k)
      (Measure.infinitePi (fun _ : ℕ => μ)) = _
    exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) k
  calc
    Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k)
        (galtonWatsonOffspringArrayLaw μ) =
      Measure.map (fun row : ℕ → ℕ => row k)
        (Measure.map (fun ω : GaltonWatsonOffspringArray => ω n)
          (galtonWatsonOffspringArrayLaw μ)) := by
      rw [Measure.map_map (measurable_pi_apply k) (measurable_pi_apply n)]
      rfl
    _ = μ := by rw [houter, hinner]

end ProSto.Conditioning
