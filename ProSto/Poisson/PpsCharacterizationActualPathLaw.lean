import ProSto.Poisson.PpsCharacterizationFiniteTrajectoryEquality
import Mathlib.MeasureTheory.Constructions.Projective

/-! Source `pps-carac` (ii) ⇒ (i): the stipulated increment laws determine
the actual trajectory law, via arbitrary finite observation sets and cylinder
uniqueness. The comparison law is the genuine iid counting construction. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_source_poisson_increments_actual_path_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    HasLaw (fun ω (t : ℝ≥0) => N ω (t : ℝ)) (sourcePoissonProcessLaw rate) P := by
  have hm : Measurable (fun ω (t : ℝ≥0) => N ω (t : ℝ)) :=
    Measurable.of_eval fun t => hN t t.prop
  refine ⟨hm.aemeasurable, ?_⟩
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ≥0 => (P.map (fun ω (t : ℝ≥0) => N ω (t : ℝ))).map I.restrict)
    (fun _ => rfl)
  intro I
  have hrest : Measurable (I.restrict : (ℝ≥0 → ℕ) → (I → ℕ)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hcan : Measurable (fun w (t : ℝ≥0) => ppsCanonicalCount w (t : ℝ)) := measurable_sourcePoissonPath
  change (sourcePoissonProcessLaw rate).map I.restrict =
    (P.map (fun ω (t : ℝ≥0) => N ω (t : ℝ))).map I.restrict
  rw [← ppsCanonicalCount_path_law rate, Measure.map_map hrest hcan, Measure.map_map hrest hm]
  exact (pps_source_finite_trajectory_equality P N rate hr hN hzero hmono hII I).symm

end ProSto.Poisson
