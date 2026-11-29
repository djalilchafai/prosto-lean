import ProSto.Brownian.BmdensActualHittingDensity
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The strong-Markov/reflection route to the law of the first level hit
cited in the French Brownian chapter at lines 816–818. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProSto.Brownian

/-- The positive-level reflection argument, with the actual extended hit and
all six probabilities in the cited CDF calculation. Reflection is the symmetry
of the whole stopped future jointly with the first-hit time. -/
theorem IsFrenchSourceBrownian.first_hit_law_by_reflection
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a : ℝ) (ha : 0 < a) :
    let X := fun t ω => B t ω 0
    let T := brownianLevelHittingTime X a
    let Y := scalarBrownianStoppedShift X T
    P.map (fun ω => (T ω, Y ω)) = P.map (fun ω => (T ω, fun s => -Y ω s)) ∧
    (∀ t : ℝ≥0,
      let p := P {ω | T ω ≤ t}
      let q := P {ω | a ≤ pathSupremum (B := X) t ω}
      let r := P {ω | a ≤ |X t ω|}
      let s := P {ω | a^2 ≤ (X t ω)^2}
      let u := P {ω | a^2 ≤ (t : ℝ) * (X 1 ω)^2}
      let v := P {ω | a^2/(X 1 ω)^2 ≤ (t : ℝ)}
      p=q ∧ q=r ∧ r=s ∧ s=u ∧ u=v) ∧
    P.map (fun ω => (T ω).toReal) = P.map (fun ω => a^2/(X 1 ω)^2) ∧
    P.map (fun ω => (T ω).toReal) = volume.withDensity (brownianLevyDensity a) := by
  let X := fun t ω => B t ω 0
  let T := brownianLevelHittingTime X a
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  let : P.IsComplete := hF.ambient_isComplete
  let G := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration X hm)
  have had (r : ℝ≥0) : Measurable[G r] (X r) :=
    (bmprop_natural_adapted X hm r).mono (brownianNullAugmentedFiltration_base_le P _ r) le_rfl
  have ht : IsStoppingTime G T := brownianLevelHittingTime_isStoppingTime P G
    (brownianNullAugmentedFiltration_complete P _) X had hX.cont a
  have hf : ∀ᵐ ω ∂P, T ω < ∞ :=
    (brownianLevelHittingTime_finite_ae hX hm).mono fun ω hω => (hω a).1
  have hs := scalarBrownian_finite_stopped_pair_symmetry P X hX hm T ht hf
  have habs (v : ℝ) : a ≤ |v| ↔ a^2 ≤ v^2 := by
    rw [← sq_abs v, sq_le_sq₀ ha.le (abs_nonneg v)]
  have hne : ∀ᵐ ω ∂P, X 1 ω ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using brownian_positive_time_no_atom hX 1 (by norm_num) 0
  refine ⟨hs.2.2, ?_, bmdens_positive_inverse_square_law P X hX hm a ha,
    bmdens_actual_hitting_density P F hF X hX hm a ha.ne'⟩
  intro t
  dsimp only
  have hsLaw := congrArg (fun μ : Measure ℝ => μ (Ici a)) (bmreflec_supremum_abs_law P X hX hm t)
  rw [Measure.map_apply (brownian_pathSupremum_measurable P X hm hX.cont t) measurableSet_Ici,
    Measure.map_apply (hm t).abs measurableSet_Ici] at hsLaw
  have hsets : {ω | a ≤ |X t ω|} = {ω | a^2 ≤ (X t ω)^2} :=
    Set.ext fun ω => habs _
  have hscale : {ω | a ≤ |Real.sqrt (t : ℝ) * X 1 ω|} =
      {ω | a^2 ≤ (t : ℝ) * (X 1 ω)^2} := by
    ext ω
    simp only [mem_ofPred_eq, habs, mul_pow, Real.sq_sqrt t.coe_nonneg]
  refine ⟨measure_congr ?_, hsLaw, congrArg P hsets, ?_, measure_congr ?_⟩
  · filter_upwards [hX.cont, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
    exact propext (brownian_hit_le_iff_sup_of_zero X a ha.le ω t hc hz)
  · exact (congrArg P hsets.symm).trans ((bmdens_scaled_endpoint_tail hX hm t a).trans (congrArg P hscale))
  · filter_upwards [hne] with ω hω
    exact propext (div_le_iff₀ (sq_pos_of_ne_zero hω)).symm

end ProSto.Brownian
