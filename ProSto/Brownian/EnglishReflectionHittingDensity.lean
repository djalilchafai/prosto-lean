import ProSto.Brownian.EnglishSupremumMeasurabilityCompanions
import ProSto.Brownian.EnglishHittingInverseSquareSigns
import ProSto.Brownian.BmdensJointDensitySource
import ProSto.Brownian.BrownianMeasureCompletion
import ProSto.Gaussian.SourceChiSquareGammaDensity

/-! English density corollary and its reflection calculation on the original
Brownian probability space, including the signs of the level and time zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

private theorem completion_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {f : Ω → E} (hf : AEMeasurable f P) :
    (P.completion.map (fun x : NullMeasurableSpace Ω P => f x)) = P.map f := by
  have hc : AEMeasurable (fun x : NullMeasurableSpace Ω P => f x) P.completion :=
    hf.comp_quasiMeasurePreserving (brownian_completion_identity_measurePreserving P).quasiMeasurePreserving
  ext D hD
  rw [Measure.map_apply_of_aemeasurable hc hD, Measure.map_apply_of_aemeasurable hf hD]
  rfl

/-- The joint supremum/endpoint density and the signed first-hit distribution,
on an arbitrary probability space carrying the specified Brownian motion. -/
theorem english_hitting_actual_density_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) :
    (∀ t : ℝ≥0, 0 < t → P.map (brownianSupremumEndpoint B t) =
      volume.withDensity (fun p => ENNReal.ofReal (brownianSupremumEndpointDensityReal t p))) ∧
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2)) ∧
    (∀ a : ℝ, a ≠ 0 → P.map (brownianLevelHittingReal B a) =
      volume.withDensity (brownianLevyDensity a)) ∧
    P.map (brownianLevelHittingReal B 0) = Measure.dirac (0:ℝ) ∧
    P.map (brownianLevelHittingReal B 0) ≠ volume.withDensity (brownianLevyDensity 0) := by
  let := brownian_completion_isProbability P
  let Q := P.completion
  have hQ := brownian_completion_isBrownian P hB
  have hmQ := brownian_completion_eval_measurable P B hm
  let G := brownianNullAugmentedFiltration Q (scalarBrownianNaturalFiltration B hmQ)
  have hG : BrownianCompleteFiltration Q G := brownianNullAugmentedFiltration_complete Q _
  have hhit (a : ℝ) : AEMeasurable (brownianLevelHittingReal B a) P :=
    ENNReal.measurable_toReal.comp_aemeasurable (source_levelHit_aemeasurable P B hm hB.cont a)
  refine ⟨fun t ht => ?_, fun a => ?_, fun a ha => ?_, brownian_actual_hitting_zero_law P B hB, ?_⟩
  · have hs : AEMeasurable (brownianSupremumEndpoint B t) P :=
      (source_pathSupremum_aemeasurable P B hm hB.cont t).prodMk (hm t).aemeasurable
    rw [← completion_map P hs]
    exact bmdens_source_item_one Q G hG B hQ hmQ t ht
  · rw [← completion_map P (hhit a), ← completion_map P
      (show AEMeasurable (fun ω => a^2/(B 1 ω)^2) P from
        (measurable_const.div ((hm 1).pow_const 2)).aemeasurable)]
    exact bmdens_inverse_square_law Q G hG B hQ hmQ a
  · rw [← completion_map P (hhit a)]
    exact bmdens_actual_hitting_density Q G hG B hQ hmQ a ha
  · rw [brownian_actual_hitting_zero_law P B hB]
    have hz : brownianLevyDensity 0 = 0 := by
      funext t; simp [brownianLevyDensity,brownianLevyDensityReal]
    rw [hz, withDensity_zero]
    exact NeZero.ne _

/-- The Lévy law is the scaled reciprocal pushforward of a gamma law with
shape and rate both one half. Level zero makes the scaling degenerate. -/
theorem english_hit_inverse_gamma_representation (a : ℝ) :
    levyGaussianInverseLaw a = (gammaMeasure (1/2) (1/2)).map (fun y : ℝ => a^2/y) := by
  rw [levyGaussianInverseLaw_inverse_chi_square, hittingChiSquareOneLaw_eq_source_chiSquare,
    ProSto.Gaussian.chiSquareLaw_eq_gammaMeasure 1 (by decide)]
  norm_num

/-- Separate the sign-sensitive hitting/supremum steps from the endpoint
scaling and division steps, which are valid at every real level. -/
theorem english_hit_cutoff_equalities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) (t : ℝ≥0) :
    let p := P {ω | brownianLevelHittingTime B a ω ≤ t}
    let q := P {ω | a ≤ pathSupremum (B := B) t ω}
    let r := P {ω | a ≤ |B t ω|}
    let s := P {ω | a^2 ≤ (B t ω)^2}
    let u := P {ω | a^2 ≤ (t : ℝ) * (B 1 ω)^2}
    let v := P {ω | a^2/(B 1 ω)^2 ≤ (t : ℝ)}
    (0 ≤ a → p=q) ∧ q=r ∧ (0 ≤ a → r=s) ∧ s=u ∧ u=v := by
  have habs (x : ℝ) : |a| ≤ |x| ↔ a^2 ≤ x^2 := by
    rw [← sq_abs a, ← sq_abs x, sq_le_sq₀ (abs_nonneg a) (abs_nonneg x)]
  have harg : {ω | |a| ≤ |Real.sqrt (t : ℝ) * B 1 ω|} =
      {ω | a^2 ≤ (t : ℝ) * (B 1 ω)^2} := by
    ext ω; simp only [mem_ofPred_eq, habs, mul_pow, Real.sq_sqrt t.coe_nonneg]
  have hZ : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := ae_iff.mpr (by
    simpa using brownian_positive_time_no_atom hB 1 zero_lt_one 0)
  refine ⟨fun ha => ?_, ?_, fun ha => ?_, ?_, ?_⟩
  · refine measure_congr ((hB.cont.and hB.toIsPreBrownianReal.eval_zero_ae_eq_zero).mono ?_)
    intro ω hω
    exact propext (brownian_hit_le_iff_sup_of_zero B a ha ω t hω.1 hω.2)
  · let := brownian_completion_isProbability P
    have hs := congrArg (fun μ : Measure ℝ => μ (Ici a))
      (bmreflec_supremum_abs_law P.completion B (brownian_completion_isBrownian P hB)
        (brownian_completion_eval_measurable P B hm) t)
    rw [Measure.map_apply (brownian_pathSupremum_measurable P.completion B
      (brownian_completion_eval_measurable P B hm) (brownian_completion_isBrownian P hB).cont t)
      measurableSet_Ici,
      Measure.map_apply (brownian_completion_eval_measurable P B hm t).abs measurableSet_Ici] at hs
    exact hs
  · apply congrArg P
    ext ω
    simpa [abs_of_nonneg ha] using habs (B t ω)
  · have hs : {ω | |a| ≤ |B t ω|} = {ω | a^2 ≤ (B t ω)^2} := Set.ext fun ω => habs _
    exact (congrArg P hs.symm).trans ((bmdens_scaled_endpoint_tail hB hm t |a|).trans (congrArg P harg))
  · exact measure_congr (hZ.mono fun ω hω => propext (div_le_iff₀ (sq_pos_of_ne_zero hω)).symm)

/-- At a negative level the transition from the absolute-endpoint threshold
to its squared threshold already fails at time zero. -/
theorem english_hit_negative_square_step_at_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (a : ℝ) (ha : a < 0) :
    P {ω | a ≤ |B 0 ω|} = 1 ∧ P {ω | a^2 ≤ (B 0 ω)^2} = 0 := by
  refine ⟨?_,?_⟩
  · rw [show {ω | a ≤ |B 0 ω|} = univ from eq_univ_of_forall (fun ω => ha.le.trans (abs_nonneg (B 0 ω))), measure_univ]
  · have h : ∀ᵐ ω ∂P, ¬ a^2 ≤ (B 0 ω)^2 := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
      simpa [hz] using ha.ne
    simpa only [not_not] using ae_iff.mp h

/-- The extended pathwise first-hit infimum is almost surely finite and has
the pushforward of the printed real inverse-square law on the original space. -/
theorem english_hit_actual_extended_inverse_square {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    (∀ᵐ ω ∂P, brownianLevelHittingTime B a ω < ∞) ∧
    P.map (brownianLevelHittingTime B a) = P.map (fun ω => ENNReal.ofReal (a^2/(B 1 ω)^2)) := by
  have hf := (brownianLevelHittingTime_finite_ae hB hm).mono (fun _ h => (h a).1)
  have he : brownianLevelHittingTime B a =ᵐ[P] ENNReal.ofReal ∘ brownianLevelHittingReal B a :=
    hf.mono fun _ h => (ENNReal.ofReal_toReal h.ne).symm
  have hr : AEMeasurable (brownianLevelHittingReal B a) P := ENNReal.measurable_toReal.comp_aemeasurable (source_levelHit_aemeasurable P B hm hB.cont a)
  have hR := (english_hitting_actual_density_laws P B hB hm).2.1 a
  have hg : Measurable (fun ω => a^2/(B 1 ω)^2) := measurable_const.div ((hm 1).pow_const 2)
  refine ⟨hf, (Measure.map_congr he).trans ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_ofReal.aemeasurable hr,
    hR, Measure.map_map ENNReal.measurable_ofReal hg]
  rfl

/-- The original time-one square has the χ²₁ law, and the original
first hit has both the inverse-χ²₁ and the inverse-gamma representations. -/
theorem english_actual_hit_inverse_chi_square_gamma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    HasLaw (fun ω => (B 1 ω)^2) (ProSto.Gaussian.chiSquareLaw 1) P ∧
    P.map (brownianLevelHittingReal B a) = levyGaussianInverseLaw a ∧
    P.map (brownianLevelHittingReal B a) =
      (gammaMeasure (1/2) (1/2)).map (fun y : ℝ => a^2/y) := by
  have hZ : HasLaw (B 1) (gaussianReal 0 1) P := hB.toIsPreBrownianReal.hasLaw_eval 1
  have hY : HasLaw (fun ω => (B 1 ω)^2) hittingChiSquareOneLaw P :=
    (show HasLaw (fun z : ℝ => z^2) hittingChiSquareOneLaw (gaussianReal 0 1) from
      ⟨by fun_prop, rfl⟩).fun_comp hZ
  have hl : P.map (brownianLevelHittingReal B a) = levyGaussianInverseLaw a := by
    rw [(english_hitting_actual_density_laws P B hB hm).2.1 a, levyGaussianInverseLaw, ← hZ.map_eq,
      Measure.map_map (show Measurable (levyInverseSquare a) from by unfold levyInverseSquare; fun_prop)
        (hm 1)]
    rfl
  exact ⟨hittingChiSquareOneLaw_eq_source_chiSquare ▸ hY, hl, hl.trans (english_hit_inverse_gamma_representation a)⟩

end ProSto.Brownian
