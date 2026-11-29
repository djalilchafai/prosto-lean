import ProSto.Brownian.BmreflecFullSourceTheorem
import ProSto.Brownian.GaussianScaledLaw

/-! Source bmdens(ii), the inverse-chi-square LAW clause: actual first-hit
CDF from reflection, Gaussian scaling, and the explicit a=0/sign reductions.
The density statements of bmdens(i),(ii) are not claimed in this module. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianLevelHittingReal {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ :=
  ((brownianLevelHittingTime B a ω).toNNReal : ℝ)

lemma brownian_level_hit_measurable_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω))
    (a : ℝ) : Measurable (brownianLevelHittingTime B a) := by
  let F : Filtration ℝ≥0 mΩ := ⟨fun _ => mΩ, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hF : BrownianCompleteFiltration P F := by
    intro N hN
    exact @measurableSet_of_null Ω mΩ P N inferInstance hN
  exact brownianLevelHittingTime_measurable P F hF B hm hc a

lemma brownian_level_hit_real_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω))
    (a : ℝ) : Measurable (brownianLevelHittingReal B a) :=
  measurable_subtype_coe.comp (ENNReal.measurable_toNNReal.comp
    (brownian_level_hit_measurable_complete P B hm hc a))

lemma bmdens_hitting_cdf_reflection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) :
    P {ω | brownianLevelHittingReal B a ω ≤ (t : ℝ)} = P {ω | a ≤ |B t ω|} := by
  have he : {ω | brownianLevelHittingReal B a ω ≤ (t : ℝ)} =ᵐ[P]
      {ω | a ≤ pathSupremum (B := B) t ω} := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm, hB.cont,
      hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hf hc hz
    have hn := (hf a).1.ne
    have hh := brownian_hit_le_iff_sup_of_zero B a ha ω t hc hz
    have ht : brownianLevelHittingReal B a ω ≤ (t : ℝ) ↔
        brownianLevelHittingTime B a ω ≤ t := by
      unfold brownianLevelHittingReal
      constructor
      · intro h
        have h' : (brownianLevelHittingTime B a ω).toNNReal ≤ t := by exact_mod_cast h
        exact (ENNReal.coe_toNNReal hn).symm.trans_le (ENNReal.coe_le_coe.mpr h')
      · intro h
        have h' : (brownianLevelHittingTime B a ω).toNNReal ≤ t :=
          ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn).trans_le h)
        exact_mod_cast h' 
    exact propext (ht.trans hh)
  rw [measure_congr he]
  have hh := congrArg (fun μ => μ (Ici a)) (bmreflec_supremum_abs_law P B hB hm t)
  rw [Measure.map_apply (brownian_pathSupremum_measurable P B hm hB.cont t) measurableSet_Ici,
    Measure.map_apply (hm t).abs measurableSet_Ici] at hh
  exact hh

lemma bmdens_scaled_endpoint_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) (a : ℝ) :
    P {ω | a ≤ |B t ω|} = P {ω | a ≤ |Real.sqrt (t : ℝ) * B 1 ω|} := by
  have hs := sqrt_mul_standard_gaussian_hasLaw P (B 1)
    (hB.toIsPreBrownianReal.hasLaw_eval 1) (t : ℝ) t.property
  rw [Real.toNNReal_coe] at hs
  have he := congrArg (fun μ => μ {x : ℝ | a ≤ |x|})
    ((hB.toIsPreBrownianReal.hasLaw_eval t).map_eq.trans hs.map_eq.symm)
  have hmeas : MeasurableSet {x : ℝ | a ≤ |x|} :=
    measurableSet_le measurable_const measurable_abs
  have hscale : Measurable (fun ω => Real.sqrt (t : ℝ) * B 1 ω) := measurable_const.mul (hm 1)
  rw [Measure.map_apply (hm t) hmeas, Measure.map_apply hscale hmeas] at he
  exact he

lemma bmdens_inverse_square_threshold (a x r : ℝ) (ha : 0 ≤ a) (hr : 0 < r)
    (hx : x ≠ 0) : a ≤ |Real.sqrt r*x| ↔ a^2/x^2 ≤ r := by
  have hsq : |Real.sqrt r*x|^2 = r*x^2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hr.le]
  have hiff : a ≤ |Real.sqrt r*x| ↔ a^2 ≤ r*x^2 := by
    constructor
    · intro h
      nlinarith [sq_nonneg (|Real.sqrt r*x|-a), abs_nonneg (Real.sqrt r*x)]
    · intro h
      by_contra hh
      have hlt := lt_of_not_ge hh
      nlinarith [abs_nonneg (Real.sqrt r*x)]
  rw [hiff, div_le_iff₀ (sq_pos_of_ne_zero hx)]

/-- The source inverse-chi-square law for positive levels, from actual CDFs. -/
theorem bmdens_positive_inverse_square_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : 0 < a) :
    P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2) := by
  have hT := brownian_level_hit_real_measurable P B hm hB.cont a
  have hR : Measurable (fun ω => a^2/(B 1 ω)^2) := measurable_const.div ((hm 1).pow_const _)
  have hne : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using brownian_positive_time_no_atom hB 1 (by norm_num) 0
  have hpos : ∀ᵐ ω ∂P, 0 < brownianLevelHittingReal B a ω := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm,
      hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hf hz
    apply lt_of_le_of_ne (show 0 ≤ brownianLevelHittingReal B a ω from
      (brownianLevelHittingTime B a ω).toNNReal.property)
    intro hh
    have htzero : (brownianLevelHittingTime B a ω).toNNReal = 0 := NNReal.eq hh.symm
    have hhit := (hf a).2
    rw [htzero, hz] at hhit
    exact ha.ne hhit
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply hT measurableSet_Iic, Measure.map_apply hR measurableSet_Iic]
  by_cases hr : 0 < r
  · let t : ℝ≥0 := ⟨r, hr.le⟩
    have hc := (bmdens_hitting_cdf_reflection P B hB hm a ha.le t).trans
      (bmdens_scaled_endpoint_tail hB hm t a)
    refine hc.trans (measure_congr ?_)
    filter_upwards [hne] with ω hω
    exact propext (bmdens_inverse_square_threshold a (B 1 ω) r ha.le hr hω)
  · apply measure_congr
    filter_upwards [hpos, hne] with ω hp hn
    have hratio : 0 < a^2/(B 1 ω)^2 := div_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hn)
    exact propext (iff_of_false (not_le_of_gt (lt_of_le_of_lt (le_of_not_gt hr) hp))
      (not_le_of_gt (lt_of_le_of_lt (le_of_not_gt hr) hratio)))
/-- The zero-level boundary is the actual first hit at time zero, AE. -/
lemma bmdens_zero_level_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    P.map (brownianLevelHittingReal B 0) = P.map (fun ω => (0 : ℝ)^2/(B 1 ω)^2) := by
  apply Measure.map_congr
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
  have hle := brownianLevelHittingTime_le_of_hit B 0 ω 0 hz
  have heq : brownianLevelHittingTime B 0 ω = 0 := le_antisymm hle zero_le
  simp only [brownianLevelHittingReal, heq, ENNReal.toNNReal_zero, NNReal.coe_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]

/-- Source bmdens(ii), equality of laws for EVERY real level, including a=0.
The printed convention is the only completeness premise. Density remains a
separate source clause. -/
theorem bmdens_inverse_square_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) :
    P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2) := by
  let : P.IsComplete := hcomplete.ambient_isComplete
  rcases lt_trichotomy 0 a with ha | ha | ha
  · exact bmdens_positive_inverse_square_law P B hB hm a ha
  · subst a
    exact bmdens_zero_level_law P hB
  · have hh := bmdens_positive_inverse_square_law P (fun t ω => -B t ω) hB.neg
      (fun t => (hm t).neg) (-a) (neg_pos.mpr ha)
    have he : brownianLevelHittingReal (fun t ω => -B t ω) (-a) =
        brownianLevelHittingReal B a := by
      funext ω
      have hset : {t : ℝ≥0 | -B t ω = -a} = {t : ℝ≥0 | B t ω = a} := by
        ext t
        exact neg_inj
      unfold brownianLevelHittingReal brownianLevelHittingTime
      rw [hset]
    rw [he] at hh
    simpa only [neg_sq] using hh

end ProSto.Brownian
