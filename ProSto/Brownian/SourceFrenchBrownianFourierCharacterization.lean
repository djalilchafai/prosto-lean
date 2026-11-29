import ProSto.Brownian.BmFourierLaplaceFullSourceTheorem
import ProSto.Brownian.EnglishBrownianInitialDefinitions

/-! Fourier characterization of one Gaussian increment and the five
equivalent characterizations of French Brownian motion, lines 331–355. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- One vector has the centered Gaussian increment law and is independent
of a past sigma-algebra exactly when its conditional Fourier tests have the
Gaussian constants at every frequency. -/
theorem gaussian_increment_independent_iff_conditional_fourier
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (D : Ω → Fin d → ℝ)
    (hD : Measurable[mΩ] D) (v : ℝ≥0) :
    (HasLaw D (sourceBrownianGaussian d v) P ∧
      Indep (MeasurableSpace.comap D inferInstance) m P) ↔
    ∀ freq : Fin d → ℝ,
      P[(fun ω => Complex.exp ((sourceBrownianDot freq (D ω) : ℂ) * Complex.I)) | m] =ᵐ[P]
        fun _ => Complex.exp (-(((v : ℝ) * sourceBrownianFrequencySquare freq / 2 : ℝ) : ℂ)) := by
  let : MeasurableSpace Ω := mΩ
  constructor
  · rintro ⟨hLaw, hi⟩ freq
    let g := fun x : Fin d → ℝ => Complex.exp ((sourceBrownianDot freq x : ℂ) * Complex.I)
    have hg : Measurable g := by unfold g sourceBrownianDot; fun_prop
    have hcond := condExp_indep_eq hD.comap_le hm
      (hg.comp (comap_measurable D)).stronglyMeasurable hi
    have hint : (∫ ω, g (D ω) ∂P) = ∫ x, g x ∂sourceBrownianGaussian d v :=
      hLaw.integral_comp (f := g) hg.aestronglyMeasurable
    simpa only [Function.comp_def, hint, g, sourceBrownianGaussian_fourier_integral] using hcond
  · exact source_conditional_fourier_law_independent P m hm D hD v

/-- With measurable observations and almost surely continuous paths, the finite
increment and initial independence clauses give the French Brownian predicate. -/
theorem frenchBrownian_iff_finite_increment_condition
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    IsFrenchSourceBrownian d P B ↔ sourceBrownianFiniteIncrementCondition P B := by
  constructor
  · exact fun h => ⟨h.independent, h.increment_law, h.initial_independent⟩
  · exact fun ⟨hi, hl, h0⟩ => ⟨⟨hm, hc, hi, hl⟩, h0⟩

/-- The five conditions in the Fourier/Laplace characterization, with French
Brownian motion on the given probability space and its natural filtration. -/
theorem frenchBrownian_fourier_laplace_characterizations
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let F := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
    List.TFAE [IsFrenchSourceBrownian d P B, sourceBrownianPastIncrementCondition P F B,
      sourceBrownianConditionalFourierCondition P F B,
      ∀ freq, Martingale (sourceBrownianFourierExponential B freq) F P,
      ∀ freq, Martingale (sourceBrownianLaplaceExponential B freq) F P] := by
  dsimp only
  rw [propext (frenchBrownian_iff_finite_increment_condition hm hc)]
  exact bmfourierlaplace_full_source_theorem P B hm h0 hc

end ProSto.Brownian
