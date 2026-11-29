import ProSto.Brownian.EnglishBrownianInitialTransport
import ProSto.Brownian.EnglishBrownianInitialModels

/-! Actual realization of any initial probability law, with independent
centered Wiener increments. Source English135–143/French141–148 initial-law
remarks, and the canonical coupling construction in ch-rappels48–69.
No Gaussianity or moment assumption is made on the initial distribution. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev ArbitraryInitialBrownianSpace (d : ℕ) :=
  (Fin d → ℝ) × BrownianSourceVectorSample d

def arbitraryInitialBrownianLaw (d : ℕ) (μ : Measure (Fin d → ℝ)) :
    Measure (ArbitraryInitialBrownianSpace d) :=
  μ.prod (brownianSourceVectorProbability d)

instance arbitraryInitialBrownianLaw_probability (d : ℕ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (arbitraryInitialBrownianLaw d μ) := by
  unfold arbitraryInitialBrownianLaw
  infer_instance

def arbitraryInitialBrownian (d : ℕ) (t : ℝ≥0)
    (p : ArbitraryInitialBrownianSpace d) : Fin d → ℝ :=
  sourceCenteredProcess (brownianSourceVectorModel d) t p.2 + p.1

theorem arbitraryInitialBrownian_initial (d : ℕ) (p : ArbitraryInitialBrownianSpace d) :
    arbitraryInitialBrownian d 0 p = p.1 := by
  simp [arbitraryInitialBrownian,sourceCenteredProcess]

theorem arbitraryInitialBrownian_center (d : ℕ) (t : ℝ≥0)
    (p : ArbitraryInitialBrownianSpace d) :
    sourceCenteredProcess (arbitraryInitialBrownian d) t p =
      sourceCenteredProcess (brownianSourceVectorModel d) t p.2 := by
  rw [sourceCenteredProcess,arbitraryInitialBrownian_initial]
  exact add_sub_cancel_right _ _

theorem arbitraryInitialBrownian_isEnglish (d : ℕ) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    IsEnglishSourceBrownian d (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) := by
  have h := (englishBrownian_actual_vector_model d).center.comp_measurePreserving
    (Prod.snd : ArbitraryInitialBrownianSpace d → BrownianSourceVectorSample d)
    (show MeasurePreserving Prod.snd (arbitraryInitialBrownianLaw d μ)
      (brownianSourceVectorProbability d) from measurePreserving_snd)
  exact h.add_random_start Prod.fst measurable_fst

theorem arbitraryInitialBrownian_initial_independent (d : ℕ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    SourceInitialCenteredIndependent (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) := by
  intro n u
  have hm : Measurable (fun ω (i : Fin n) =>
      sourceCenteredProcess (brownianSourceVectorModel d) (u i) ω) :=
    Measurable.of_eval (fun i => (brownianSourceVectorModel_measurable d (u i)).sub
      (brownianSourceVectorModel_measurable d 0))
  have h := indepFun_prod (μ := μ) (ν := brownianSourceVectorProbability d)
    (X := id) (Y := fun ω (i : Fin n) =>
      sourceCenteredProcess (brownianSourceVectorModel d) (u i) ω) measurable_id hm
  convert h using 1
  · funext p
    exact arbitraryInitialBrownian_initial d p
  · funext p i
    exact arbitraryInitialBrownian_center d (u i) p
  · rfl

theorem arbitraryInitialBrownian_isFrench (d : ℕ) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    IsFrenchSourceBrownian d (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) :=
  ⟨arbitraryInitialBrownian_isEnglish d μ,arbitraryInitialBrownian_initial_independent d μ⟩

theorem arbitraryInitialBrownian_initial_law (d : ℕ) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    HasLaw (arbitraryInitialBrownian d 0) μ (arbitraryInitialBrownianLaw d μ) := by
  have he : arbitraryInitialBrownian d 0 = (Prod.fst : ArbitraryInitialBrownianSpace d → Fin d → ℝ) := by
    funext p
    exact arbitraryInitialBrownian_initial d p
  rw [he]
  exact (show MeasurePreserving (Prod.fst : ArbitraryInitialBrownianSpace d → Fin d → ℝ)
      (arbitraryInitialBrownianLaw d μ) μ from measurePreserving_fst).hasLaw

theorem brownian_arbitrary_initial_law_realization (d : ℕ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (arbitraryInitialBrownianLaw d μ) ∧
    IsFrenchSourceBrownian d (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) ∧
    IsEnglishSourceBrownian d (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) ∧
    HasLaw (arbitraryInitialBrownian d 0) μ (arbitraryInitialBrownianLaw d μ) ∧
    SourceInitialCenteredIndependent (arbitraryInitialBrownianLaw d μ) (arbitraryInitialBrownian d) ∧
    IsGaussianProcess (sourceCenteredProcess (arbitraryInitialBrownian d))
      (arbitraryInitialBrownianLaw d μ) :=
  ⟨inferInstance,arbitraryInitialBrownian_isFrench d μ,arbitraryInitialBrownian_isEnglish d μ,
    arbitraryInitialBrownian_initial_law d μ,arbitraryInitialBrownian_initial_independent d μ,
    (arbitraryInitialBrownian_isEnglish d μ).center_isGaussianProcess⟩

end ProSto.Brownian
