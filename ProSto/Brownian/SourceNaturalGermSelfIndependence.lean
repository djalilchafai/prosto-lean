import ProSto.Brownian.BmpropBlumenthalZeroOneAEModification
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Self-independence of the natural Brownian germ in French lines 614–615,
with the positive-time process argument at lines 653–654. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Brownian

/-- Factorization holds for every pair of events in the original raw germ,
including when the process's value at zero is zero only almost surely. -/
theorem brownian_natural_germ_indep_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
    Indep (bmpropF0plusAll F) (bmpropF0plusAll F) P := by
  let F := Filtration.natural X (fun t => (hm t).stronglyMeasurable)
  change Indep (bmpropF0plusAll F) (bmpropF0plusAll F) P
  rw [← bmpropF0plus_eq_all F]
  let ε (n : ℕ) := (1 / (n + 1) : ℝ≥0)
  have hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hi := bmprop_F0plus_indep_positive_process hX hm ε hε (fun n => by dsimp [ε]; positivity)
  apply (Indep_iff _ _ P).mpr
  intro A D hA hD
  obtain ⟨Dpos, hDpos, heq⟩ := bmprop_F0plus_event_ae_positive_process hX hm D hD
  have hInter : A ∩ D =ᵐ[P] A ∩ Dpos := by
    filter_upwards [heq] with ω hω
    simp only [Set.mem_inter_iff, hω]
  rw [measure_congr hInter, (Indep_iff _ _ P).mp hi A Dpos hA hDpos, measure_congr heq]

/-- Self-independence for the intersection over all strictly positive times of
the natural filtration of the original one-dimensional French Brownian motion. -/
theorem IsFrenchSourceBrownian.natural_germ_indep_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let F := Filtration.natural (fun t ω => B t ω 0)
      (fun t => ((measurable_pi_apply 0).comp (hB.measurable t)).stronglyMeasurable)
    Indep (bmpropF0plusAll F) (bmpropF0plusAll F) P :=
  brownian_natural_germ_indep_self
    (hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0)
    (fun t => (measurable_pi_apply 0).comp (hB.measurable t))

end ProSto.Brownian
