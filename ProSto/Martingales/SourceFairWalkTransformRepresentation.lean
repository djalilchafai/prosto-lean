import ProSto.Martingales.SimpleWalkAEStartSourceTheorem
import ProSto.Martingales.SourceDiscreteTransformFormula

/-! One predictable process represents the full martingale and all of its increments
for the original symmetric walk and its raw natural filtration. -/
open MeasureTheory ProbabilityTheory Filter
namespace ProSto.Martingales

theorem source_fair_walk_transform_representation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hx : ∀ n, Measurable (X n)) (hz : X 0 =ᵐ[P] 0)
    (hind : iIndepFun (fun n ω => X (n+1) ω-X n ω) P)
    (hl : ∀ n, HasLaw (fun ω => X (n+1) ω-X n ω) simpleWalkSymmetricIncrementLaw P)
    (M : ℕ → Ω → ℝ)
    (hm : Martingale M (Filtration.natural X (fun n => (hx n).stronglyMeasurable)) P) :
    ∃ (H : ℕ → Ω → ℝ) (c : ℝ), H 0 = 0 ∧
      IsStronglyPredictable (Filtration.natural X (fun n => (hx n).stronglyMeasurable)) H ∧
      ∀ᵐ ω ∂P, M 0 ω = c ∧ ∀ n,
        M n ω - M 0 ω = discreteTransform H X n ω ∧
        M (n+1) ω-M n ω = H (n+1) ω * (X (n+1) ω-X n ω) ∧
        (X (n+1) ω-X n ω = -1 ∨ X (n+1) ω-X n ω = 1) := by
  obtain ⟨H,c,h0,hp,hm0,hs⟩ := martrepr_ae_zero_full_source_lemma P X hx hz hind hl M hm
  refine ⟨H,c,h0,IsStronglyPredictable.iff_measurable_add_one.mpr ⟨by rw [h0]; exact stronglyMeasurable_const,hp⟩,?_⟩
  have he (n : ℕ) (ω : Ω) := source_discrete_transform_weighted_steps H X
    (fun j w => X (j+1) w-X j w) (fun j w => by ring) n ω
  have hsign (n : ℕ) := (simpleWalk_increment_law_properties _ (hl n)).1
  filter_upwards [hm0,ae_all_iff.mpr hs,ae_all_iff.mpr hsign] with ω hc hw hz'
  refine ⟨hc,fun n => ⟨(hw n).trans (he n ω).symm,?_,hz' n⟩⟩
  have h1 := (hw (n+1)).trans (he (n+1) ω).symm
  have h2 := (hw n).trans (he n ω).symm
  have h3 := (source_discrete_transform_formula H X).2.2 n ω
  change M (n+1) ω-M 0 ω = _ at h1
  change M n ω-M 0 ω = _ at h2
  linarith

end ProSto.Martingales
