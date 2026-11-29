import ProSto.Brownian.SourceIndependentFutureRemoval
import ProSto.Brownian.SourceRightGermFutureIndependence

/-! At every time the right limit of the natural Brownian filtration and
the natural past agree modulo null events on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

/-- The right-hand observation field is the intersection over all strictly later times. -/
theorem brownian_right_germ_observation_window {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    F.rightCont t = (⨅ s > t, F s) := Filtration.rightCont_eq F t

theorem brownian_natural_right_germ_mod_null {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r)) (t : ℝ≥0) :
    let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
    F t ≤ F.rightCont t ∧ ∀ A, MeasurableSet[F.rightCont t] A →
      ∃ D, MeasurableSet[F t] D ∧ A =ᵐ[P] D := by
  let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
  let X := fun ω (j : Iic t) => B j.1 ω
  let Y := fun ω (u : ℝ≥0) => B (t+u) ω - B t ω
  let field := MeasurableSpace.comap (fun ω => (X ω,Y ω)) inferInstance
  let : MeasurableSpace Ω := mΩ
  have hFt : F t = MeasurableSpace.comap X inferInstance := Filtration.natural_eq_comap _ _ _
  have hsub : F (t+1) ≤ field := by
    let restore := fun (z : (Iic t → ℝ) × (ℝ≥0 → ℝ)) (j : Iic (t+1)) =>
      if h : j.1 ≤ t then z.1 ⟨j.1,h⟩ else z.1 ⟨t,mem_Iic.mpr le_rfl⟩ + z.2 (j.1-t)
    have hr : Measurable restore := by
      apply Measurable.of_eval
      intro j
      by_cases h : j.1 ≤ t
      · simp only [restore,dite_eq_left h]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [restore,dite_eq_right h]
        exact ((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
    have he : (fun ω (j : Iic (t+1)) => B j.1 ω) = restore ∘ (fun ω => (X ω,Y ω)) := by
      funext ω j
      by_cases h : j.1 ≤ t
      · simp [restore,X,h]
      · simp [restore,X,Y,h,add_tsub_cancel_of_le (le_of_not_ge h)]
    change Filtration.natural B _ (t+1) ≤ _
    rw [Filtration.natural_eq_comap,he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr.comap_le
  refine ⟨F.le_rightCont t,?_⟩
  intro A hA
  have ha' : MeasurableSet[field] A := hsub A (by
    have hle : F.rightCont t ≤ F (t+1) := by rw [Filtration.rightCont_eq]; exact iInf₂_le _ (lt_add_one t)
    exact hle A hA)
  have hx : Measurable[F.rightCont t] X := (show Measurable[F t] X from
    hFt ▸ comap_measurable X).mono (F.le_rightCont t) le_rfl
  have hy : Measurable[mΩ] Y := Measurable.of_eval fun u => (hm _).sub (hm _)
  obtain ⟨D,hD,he⟩ := remove_independent_future P (F.rightCont t) (F.rightCont.le t)
    X Y hx hy (brownian_right_germ_indep_future hB hm t) A hA ha'
  exact ⟨X ⁻¹' D,hFt ▸ ⟨D,hD,rfl⟩,he⟩

end ProSto.Brownian
