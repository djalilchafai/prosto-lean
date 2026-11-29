import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The small-time sign oscillations in the French proof, lines 655–666. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- At the reciprocal times 1/(n+1), the ordinary positive-supremum event
probabilities decrease to the mass of their intersection. Continuity from
above gives the half lower bound there; the natural germ gives mass one. -/
theorem brownian_small_time_supremum_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    let A := bmpropRawSupremumEvent (B := X)
    Antitone (fun n => P (A n)) ∧
      Tendsto (fun n => P (A n)) atTop (𝓝 (P (⋂ n, A n))) ∧
      1 / 2 ≤ P (⋂ n, A n) ∧ P (⋂ n, A n) = 1 := by
  let R := bmpropRationalEvent (B := X)
  let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
  have hmeas (n : ℕ) : MeasurableSet (R n) :=
    F.le _ _ (bmpropRationalEvent_measurable F (bmprop_natural_adapted X hm) n)
  have heq (n : ℕ) : P (bmpropRawSupremumEvent (B := X) n) = P (R n) := by
    apply measure_congr
    filter_upwards [hX.cont] with ω hc
    exact propext (positivePathSupremumEvent_iff_rational _ (bmpropTime_pos n) ω hc)
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hmeas n).nullMeasurableSet) (bmpropRationalEvent_antitone (B := X))
    ⟨0, measure_ne_top P (R 0)⟩
  have hhalf : 1 / 2 ≤ P (⋂ n, R n) :=
    ge_of_tendsto' hlim (bmpropRationalEvent_half_lower_bound hX)
  have hgerm := bmpropRationalIntersection_measurable_F0plus F (bmprop_natural_adapted X hm)
  rw [bmpropF0plus_eq_all] at hgerm
  have hone : P (⋂ n, R n) = 1 := by
    rcases bmprop_natural_zero_one_all hX hm _ hgerm with hz | ho
    · rw [hz] at hhalf
      norm_num at hhalf
    · exact ho
  dsimp only
  rw [measure_congr (ae_bmpropRawIntersection_eq_rationalIntersection hX), funext heq]
  exact ⟨fun _ _ h => measure_mono (bmpropRationalEvent_antitone h), hlim, hhalf, hone⟩

/-- On the original French Brownian space the positive and negative
reciprocal-time intersections each have mass one. Almost surely the path
takes both signs on every positive interval starting at zero. -/
theorem IsFrenchSourceBrownian.immediate_sign_oscillations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    P (⋂ n, bmpropRawSupremumEvent (B := X) n) = 1 ∧
      P (⋂ n, negativePathInfimumEvent (B := X) (bmpropTime n)) = 1 ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        pathInfimum (B := X) t ω < 0 ∧ 0 < pathSupremum (B := X) t ω := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  refine ⟨(brownian_small_time_supremum_limit hX hm).2.2.2, ?_, ?_⟩
  · rw [← bmpropNegSupIntersection_eq_infIntersection]
    exact (brownian_small_time_supremum_limit hX.neg (fun t => (hm t).neg)).2.2.2
  · filter_upwards [bmprop_right_oscillations_natural hX hm 0, h0] with ω hosc hz
    have hz' : X 0 ω = 0 := congrFun hz 0
    intro t ht
    simpa [pathInfimum, pathSupremum, hz'] using hosc t ht

end ProSto.Brownian
