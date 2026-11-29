import ProSto.Brownian.EnglishBrownianMarkovDefinitions
import ProSto.Brownian.EnglishBrownianMarkovConditionalAveraging

/-! A primitive past-independent increment with its actual Gaussian law
implies the Markov equality for that time pair. This is an implication used
to separate the source readings, not a contract at the source endpoints. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_natural_independent_increment_conditional_pair
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀t, Measurable (B t))
    (s t : ℝ≥0) (v : ℝ≥0)
    (hl : HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d v) P)
    (hi : Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
      (Filtration.natural B (fun r => (hm r).stronglyMeasurable) s) P)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀x, ‖f x‖ ≤ C) :
    (P[(fun ω => f (B t ω)) | Filtration.natural B (fun r => (hm r).stronglyMeasurable) s] =ᵐ[P]
      fun ω => ∫ z, f (B s ω+z) ∂sourceBrownianGaussian d v) ∧
    (P[(fun ω => f (B t ω)) | sourceMarkovCurrentSigma B s] =ᵐ[P]
      fun ω => ∫ z, f (B s ω+z) ∂sourceBrownianGaussian d v) := by
  let X : Ω → Iic s → Fin d → ℝ := fun ω u => B u ω
  let D : Ω → Fin d → ℝ := fun ω => B t ω-B s ω
  let e : (Iic s → Fin d → ℝ) → Fin d → ℝ := fun p => p ⟨s,mem_Iic.mpr le_rfl⟩
  have hX : Measurable X := Measurable.of_eval fun u => hm u
  have hD : Measurable D := (hm t).sub (hm s)
  have hhist := hi
  rw [Filtration.natural_eq_comap] at hhist
  have hi' : IndepFun X D P := ((IndepFun_iff_Indep _ _ _).mpr hhist).symm
  have h := source_independent_increment_conditional_average hX hD hi' v hl e
    (measurable_pi_apply _) f hf C hb
  have he : (fun ω => f (e (X ω)+D ω))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    dsimp [e,X,D]
    abel
  rw [he] at h
  have ha := (Filtration.stronglyAdapted_natural (fun r => (hm r).stronglyMeasurable) s).measurable
  have hiS := indep_of_indep_of_le_right hi ha.comap_le
  have hiS' : IndepFun (B s) D P := ((IndepFun_iff_Indep _ _ _).mpr hiS).symm
  have hS := source_independent_increment_conditional_average (hm s) hD hiS' v hl
    id measurable_id f hf C hb
  have heS : (fun ω => f (B s ω+D ω))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    dsimp [D]
    abel
  change P[(fun ω => f (B s ω+D ω)) | sourceMarkovCurrentSigma B s] =ᵐ[P] _ at hS
  rw [heS] at hS
  refine ⟨?_,hS⟩
  rw [Filtration.natural_eq_comap]
  exact h

end ProSto.Brownian
