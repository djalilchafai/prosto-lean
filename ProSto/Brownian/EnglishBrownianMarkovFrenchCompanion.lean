import ProSto.Brownian.EnglishBrownianMarkovDefinitions
import ProSto.Brownian.FrenchBrownianArbitraryInitialNaturalFiltration
import ProSto.Brownian.EnglishBrownianMarkovConditionalAveraging

/-! Labelled strong-French companions for arbitrary initial laws and the
actual natural filtration, on the original probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsFrenchSourceBrownian.natural_Brownian_transition
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    SourceNaturalBrownianTransition P B hB.measurable := by
  intro s t hst f hf C hb
  let X : Ω → Iic s → Fin d → ℝ := fun ω u => B u ω
  let D : Ω → Fin d → ℝ := fun ω => B t ω-B s ω
  let e : (Iic s → Fin d → ℝ) → Fin d → ℝ := fun p => p ⟨s,mem_Iic.mpr le_rfl⟩
  have hX : Measurable X := Measurable.of_eval fun u => hB.measurable u
  have hD : Measurable D := (hB.measurable t).sub (hB.measurable s)
  have hi := hB.natural_increment_independent s t hst
  rw [Filtration.natural_eq_comap] at hi
  have hi' : IndepFun X D P := ((IndepFun_iff_Indep _ _ _).mpr hi).symm
  have h := source_independent_increment_conditional_average hX hD hi' (t-s)
    (hB.increment_law s t hst) e (measurable_pi_apply _) f hf C hb
  have he : (fun ω => f (e (X ω)+D ω))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    dsimp [e,X,D]
    abel
  rw [he] at h
  rw [Filtration.natural_eq_comap]
  exact h

theorem IsFrenchSourceBrownian.current_Brownian_transition
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    (s t : ℝ≥0) (hst : s≤t) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀x, ‖f x‖ ≤ C) :
    P[(fun ω => f (B t ω)) | sourceMarkovCurrentSigma B s] =ᵐ[P]
      fun ω => ∫ z, f (B s ω+z) ∂sourceBrownianGaussian d (t-s) := by
  have ha := (Filtration.stronglyAdapted_natural
    (fun r => (hB.measurable r).stronglyMeasurable) s).measurable
  have hi := indep_of_indep_of_le_right (hB.natural_increment_independent s t hst) ha.comap_le
  have hi' : IndepFun (B s) (fun ω => B t ω-B s ω) P :=
    ((IndepFun_iff_Indep _ _ _).mpr hi).symm
  have h := source_independent_increment_conditional_average (hB.measurable s)
    ((hB.measurable t).sub (hB.measurable s)) hi' (t-s) (hB.increment_law s t hst)
    id measurable_id f hf C hb
  have he : (fun ω => f (B s ω+(B t ω-B s ω)))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    abel
  change P[(fun ω => f (B s ω+(B t ω-B s ω))) | sourceMarkovCurrentSigma B s] =ᵐ[P] _ at h
  rw [he] at h
  exact h

theorem IsFrenchSourceBrownian.natural_general_markov
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    SourceNaturalBoundedTestMarkov P B hB.measurable := by
  intro s t hst f hf C hb
  exact (hB.natural_Brownian_transition s t hst f hf C hb).trans
    (hB.current_Brownian_transition s t hst f hf C hb).symm

end ProSto.Brownian
