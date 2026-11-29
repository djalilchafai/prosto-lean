import ProSto.Conditioning.GaltonWatsonCanonicalIidRows

/-! Every scalar coordinate of the canonical nested offspring array has law μ,
and the whole family indexed by `(generation, individual)` is mutually
independent. This remains a probability-space lemma; no source claim is closed.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Conditioning

/-- The scalar offspring entries in the canonical nested product model are
jointly iid with common law `μ`. -/
theorem galtonWatson_scalar_coordinates_iid
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∀ p : ℕ × ℕ,
      HasLaw (fun ω : GaltonWatsonOffspringArray => ω p.1 p.2) μ
        (galtonWatsonOffspringArrayLaw μ)) ∧
      iIndepFun
        (fun p : ℕ × ℕ =>
          fun ω : GaltonWatsonOffspringArray => ω p.1 p.2)
        (galtonWatsonOffspringArrayLaw μ) := by
  haveI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  constructor
  · intro p
    constructor
    · exact ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable
    · calc
      (galtonWatsonOffspringArrayLaw μ).map
          (fun ω : GaltonWatsonOffspringArray => ω p.1 p.2) =
          ((galtonWatsonOffspringArrayLaw μ).map
            (fun ω : GaltonWatsonOffspringArray => ω p.1)).map
              (fun row : ℕ → ℕ => row p.2) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = (Measure.infinitePi (fun _ : ℕ => μ)).map
            (fun row : ℕ → ℕ => row p.2) := by
        rw [galtonWatsonOffspringArrayLaw, Measure.infinitePi_map_eval]
        rfl
      _ = μ := by
        rw [Measure.infinitePi_map_eval]
  · change iIndepFun
      (fun p : ℕ × ℕ => fun ω : ℕ → ℕ → ℕ => ω p.1 p.2)
      (Measure.infinitePi
        (fun i : ℕ => Measure.infinitePi (fun _ : ℕ => μ)))
    exact iIndepFun_uncurry_infinitePi'
      (μ := fun _ _ : ℕ => μ)
      (mX := fun _ _ => measurable_id)

end ProSto.Conditioning
