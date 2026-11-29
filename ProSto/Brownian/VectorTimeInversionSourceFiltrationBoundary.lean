import ProSto.Brownian.VectorTimeInversionSourceBrownian

/-! French414–419: time inversion uses its own natural filtration, not the
original Brownian past. Nonadaptation is valid only in positive dimension;
the empty-coordinate boundary is treated separately below. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownian.timeInversion_not_adapted_half
    {F : Filtration ℝ≥0 mΩ} (hB : IsSourceFilteredBrownian d P F B) (i : Fin d) :
    ¬ Measurable[F (1/2)] (sourceVectorTimeInversion B (1/2)) := by
  intro ha
  let hE := hB.isEnglishSourceBrownian
  have hm (t : ℝ≥0) : MemLp (fun ω => B t ω i) 2 P :=
    ((hE.zeroStart_isGaussianProcess hB.zero_ae).hasGaussianLaw_eval t).eval i |>.memLp_two
  have hI := indep_of_indep_of_le_right (hB.increment_indep (1/2) 2 (by norm_num))
    (measurable_iff_comap_le.mp ha)
  have hF : IndepFun (fun ω => B 2 ω i-B (1/2) ω i)
      (fun ω => sourceVectorTimeInversion B (1/2) ω i) P :=
    ((IndepFun_iff_Indep _ _ _).mpr hI).comp (measurable_pi_apply i) (measurable_pi_apply i)
  have he : (fun ω => sourceVectorTimeInversion B (1/2) ω i) =
      (fun ω => (1/2:ℝ)*B 2 ω i) := by
    funext ω
    norm_num [sourceVectorTimeInversion]
  rw [he] at hF
  have hc := hF.covariance_eq_zero ((hm 2).sub (hm (1/2))) ((hm 2).const_mul (1/2))
  rw [covariance_fun_sub_left (hm 2) (hm (1/2)) ((hm 2).const_mul (1/2)),
    covariance_const_mul_right,covariance_const_mul_right,
    hE.zeroStart_coordinate_covariance hB.zero_ae i i 2 2,
    hE.zeroStart_coordinate_covariance hB.zero_ae i i (1/2) 2] at hc
  norm_num at hc

theorem IsEnglishSourceBrownian.timeInversion_not_adapted_original_natural
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (hd : 0 < d) :
    ¬ Measurable[Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable) (1/2)]
      (sourceVectorTimeInversion B (1/2)) :=
  (hB.natural_filtered_of_zero h0).timeInversion_not_adapted_half ⟨0,hd⟩

theorem IsEnglishSourceBrownian.timeInversion_not_original_natural_filtered
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (hd : 0 < d) :
    ¬ IsSourceFilteredBrownian d P
      (Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable))
      (sourceVectorTimeInversion B) := by
  intro h
  exact hB.timeInversion_not_adapted_original_natural h0 hd (h.adapted (1/2))

/-- Every process into the zero-dimensional vector space is pointwise zero. -/
theorem sourceVectorTimeInversion_zero_dimension
    (B : ℝ≥0 → Ω → Fin 0 → ℝ) (t : ℝ≥0) (ω : Ω) : sourceVectorTimeInversion B t ω=0 := by
  ext i
  exact Fin.elim0 i

theorem sourceVectorTimeInversion_zero_dimension_filtered
    (B : ℝ≥0 → Ω → Fin 0 → ℝ) (F : Filtration ℝ≥0 mΩ) :
    IsSourceFilteredBrownian 0 P F (sourceVectorTimeInversion B) := by
  have he : sourceVectorTimeInversion B = fun _ _ => (0 : Fin 0 → ℝ) := by
    funext t ω
    exact sourceVectorTimeInversion_zero_dimension B t ω
  rw [he]
  refine ⟨fun _ => measurable_const,Eventually.of_forall (fun _ => continuous_const),
    Eventually.of_forall (fun _ => rfl),?_,?_⟩
  · intro s t hst
    have hz : sourceBrownianGaussian 0 (t-s) = Measure.dirac (0 : Fin 0 → ℝ) := by
      apply Measure.ext
      intro s hs
      by_cases h : (0 : Fin 0 → ℝ) ∈ s
      · have he : s = Set.univ := by
          apply Set.eq_univ_of_forall
          intro x
          exact (Subsingleton.elim (0 : Fin 0 → ℝ) x) ▸ h
        simp [he,sourceBrownianGaussian]
      · have he : s = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact h ((Subsingleton.elim x (0 : Fin 0 → ℝ)) ▸ hx)
        simp [he]
    simp only [sub_self]
    exact ⟨measurable_const.aemeasurable,by simp [hz]⟩
  · intro s t hst
    simpa only [sub_self,MeasurableSpace.comap_const] using
      (indep_bot_left (m' := F s) (μ := P))

end ProSto.Brownian
