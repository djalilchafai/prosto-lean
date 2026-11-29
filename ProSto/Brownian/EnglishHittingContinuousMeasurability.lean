import ProSto.Brownian.EnglishHittingRationalExtrema

/-! Everywhere continuity supplies raw measurability without completion;
AE continuity alone is handled separately. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem source_pathSupremum_measurable_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (t : ℝ≥0) :
    Measurable (pathSupremum (B := B) t) := by
  by_cases ht : t=0
  · subst t
    convert hm 0 using 1
    funext ω
    simp [pathSupremum]
  · apply measurable_of_Ioi
    intro a
    have he : (pathSupremum (B := B) t) ⁻¹' Ioi a=bmpropRationalSupLevelEvent (B := B) t a := by
      ext ω
      exact pathSupremum_gt_iff_rational t (lt_of_le_of_ne zero_le (Ne.symm ht)) a ω (hc ω)
    rw [he]
    exact bmpropRationalSupLevelEvent_measurable hm t a

theorem source_pathInfimum_measurable_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (t : ℝ≥0) :
    Measurable (pathInfimum (B := B) t) := by
  have h := (source_pathSupremum_measurable_of_continuous (fun s ω => -B s ω)
    (fun s => (hm s).neg) (fun ω => (hc ω).neg) t).neg
  convert h using 1
  funext ω
  exact (neg_neg _).symm.trans (congrArg Neg.neg (pathSupremum_neg_eq_neg_pathInfimum t ω)).symm

theorem source_levelHit_measurable_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun s => B s ω)) (a : ℝ) :
    Measurable (brownianLevelHittingTime B a) := by
  apply measurable_of_Iic
  intro u
  by_cases hu : u=∞
  · subst u
    simp
  · have he : (brownianLevelHittingTime B a) ⁻¹' Iic u =
        {ω | pathInfimum (B := B) u.toNNReal ω≤a ∧ a≤pathSupremum (B := B) u.toNNReal ω} := by
      ext ω
      rw [mem_preimage,mem_Iic,← ENNReal.coe_toNNReal hu]
      exact brownianLevelHittingTime_le_iff_inf_sup B a ω _ (hc ω)
    rw [he]
    exact (measurableSet_le (source_pathInfimum_measurable_of_continuous B hm hc _) measurable_const).inter
      (measurableSet_le measurable_const (source_pathSupremum_measurable_of_continuous B hm hc _))
theorem source_levelHit_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) (a : ℝ) :
    AEMeasurable (brownianLevelHittingTime B a) P := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let V := fun t ω => if ω∈N then (0 : ℝ) else B t ω
  have hmV (t : ℝ≥0) : Measurable (V t) := measurable_const.ite hN (hm t)
  have hcV (ω : Ω) : Continuous (fun t => V t ω) := by
    by_cases hω : ω∈N
    · simpa only [V,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · have hh : Continuous (fun t => B t ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa only [V,ite_eq_right hω] using hh
  apply (source_levelHit_measurable_of_continuous V hmV hcV a).aemeasurable.congr
  have hnot : ∀ᵐ ω ∂P, ω∉N := ae_iff.mpr (by simpa using hnull)
  filter_upwards [hnot] with ω hω
  simp only [brownianLevelHittingTime,V,ite_eq_right hω]

end ProSto.Brownian
