import Mathlib.Probability.Independence.InfinitePi

/-! Canonical source probability space for the Galton–Watson iid offspring
array, as an infinite product of iid rows. This is an actual realization of
the stated array, not a conditional-mean premise. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

set_option maxHeartbeats 1000000

/-- Law of one infinite offspring row, with iid coordinates of law μ. -/
noncomputable def galtonWatsonOffspringRowLaw (μ : Measure ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => μ)

/-- Canonical array space: each generation row is an iid sequence. -/
abbrev GaltonWatsonOffspringArray := ℕ → (ℕ → ℕ)

/-- Product law of iid offspring rows. -/
noncomputable def galtonWatsonOffspringArrayLaw (μ : Measure ℕ) :
    Measure GaltonWatsonOffspringArray :=
  Measure.infinitePi (fun _ : ℕ => galtonWatsonOffspringRowLaw μ)

theorem galtonWatson_rowLaw_probability (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ))
  infer_instance

theorem galtonWatson_arrayLaw_probability (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (galtonWatsonOffspringArrayLaw μ) := by
  change IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => galtonWatsonOffspringRowLaw μ))
  letI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  infer_instance

/-- The actual offspring rows are mutually independent under the canonical
array law; each row itself has the iid product law μ^ℕ. -/
theorem galtonWatson_rows_iid (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    iIndepFun (fun n (ω : GaltonWatsonOffspringArray) => ω n)
      (galtonWatsonOffspringArrayLaw μ) := by
  letI : IsProbabilityMeasure (galtonWatsonOffspringRowLaw μ) :=
    galtonWatson_rowLaw_probability μ
  exact iIndepFun_infinitePi (fun _ => measurable_id)

end ProSto.Conditioning
