import ProSto.Basics.IidRealLILIntervalExit
import ProSto.Brownian.WienerSourcePathSpace

/-! Jointly measurable actual exits on continuous path space. All paths in
this auxiliary space are continuous, so the rational extrema identification
is pointwise and introduces no raw/AE measurability gap.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_pathSupremum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Measurable (pathSupremum (B := B) t) := by
  by_cases ht : t = 0
  · subst t
    have he : pathSupremum (B := B) 0 = B 0 := by
      funext ω
      simp [pathSupremum, Icc_self]
    rw [he]
    exact hm 0
  · apply measurable_of_Ioi
    intro a
    have he : pathSupremum (B := B) t ⁻¹' Ioi a = bmpropRationalSupLevelEvent (B := B) t a := by
      ext ω
      exact pathSupremum_gt_iff_rational t (lt_of_le_of_ne bot_le (Ne.symm ht)) a ω (hc ω)
    rw [he]
    unfold bmpropRationalSupLevelEvent
    apply MeasurableSet.iUnion
    intro q
    split_ifs
    · exact measurableSet_Ioi.preimage (hm _)
    · exact MeasurableSet.empty

theorem iidRealLIL_pathInfimum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Measurable (pathInfimum (B := B) t) := by
  have hh := (iidRealLIL_pathSupremum_measurable (fun t ω => -B t ω)
    (fun t => (hm t).neg) (fun ω => (hc ω).neg) t).neg
  have he : pathInfimum (B := B) t = fun ω => -pathSupremum (B := fun s ω => -B s ω) t ω := by
    funext ω
    rw [pathSupremum_neg_eq_neg_pathInfimum, neg_neg]
  rw [he]
  exact hh

theorem iidRealLIL_random_level_measurable_continuous {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (A : Ω → ℝ) (hA : Measurable A) :
    Measurable (fun ω => brownianLevelHittingTime B (A ω) ω) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : r = ∞
  · subst r
    simp only [Iic_top, preimage_univ, MeasurableSet.univ]
  · lift r to ℝ≥0 using hr with t
    have he : (fun ω => brownianLevelHittingTime B (A ω) ω) ⁻¹' Iic (t : ℝ≥0∞) =
        {ω | pathInfimum (B := B) t ω ≤ A ω ∧ A ω ≤ pathSupremum (B := B) t ω} := by
      ext ω
      exact brownianLevelHittingTime_le_iff_inf_sup B (A ω) ω t (hc ω)
    rw [he]
    exact (measurableSet_le (iidRealLIL_pathInfimum_measurable B hm hc t) hA).inter
      (measurableSet_le hA (iidRealLIL_pathSupremum_measurable B hm hc t))

def iidRealLILPathExit (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : ℝ≥0∞ :=
  iidRealLILIntervalExit (fun t (w : C(ℝ≥0, ℝ)) => w t) z.2.1 z.2.2 z.1

theorem iidRealLILPathExit_measurable : Measurable iidRealLILPathExit := by
  have hm (t : ℝ≥0) : Measurable (fun z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) => z.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have hc (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : Continuous (fun t => z.1 t) := z.1.continuous
  exact (iidRealLIL_random_level_measurable_continuous _ hm hc
    (fun z => -(z.2.1 : ℝ)) (by fun_prop)).min
      (iidRealLIL_random_level_measurable_continuous _ hm hc
        (fun z => (z.2.2 : ℝ)) (by fun_prop))

def iidRealLILPathExitValue (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : ℝ :=
  z.1 (iidRealLILPathExit z).toNNReal

theorem iidRealLILPathExitValue_measurable : Measurable iidRealLILPathExitValue := by
  have he : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2) := continuous_eval.measurable
  exact he.comp (measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp iidRealLILPathExit_measurable))

end ProSto.Basics
