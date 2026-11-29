import ProSto.Poisson.SourcePoissonArbitraryIidLaw
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv

/-! Age dependence and nonexplosion of iid Weibull renewal clocks. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- The positive scale λ is written through c=λ^(−k). -/
def weibullSurvival (c k t : ℝ) := Real.exp (-c * t^k)

theorem weibull_residual_survival (c k a h : ℝ) :
    weibullSurvival c k (a+h) / weibullSurvival c k a =
      Real.exp (-c*((a+h)^k-a^k)) := by
  rw [weibullSurvival,weibullSurvival,← Real.exp_sub]
  ring_nf

/-- The residual survival decreases with age for k>1 and increases for
0<k<1. At k=1 it is independent of age. -/
theorem weibull_residual_age (c k h : ℝ) (hc : 0<c) (hk : 0<k) (hh : 0<h) :
    let R := fun a => weibullSurvival c k (a+h) / weibullSurvival c k a
    (1<k → StrictAntiOn R (Ioi 0)) ∧ (k<1 → StrictMonoOn R (Ioi 0)) ∧
    (k=1 → ∀ a, R a = Real.exp (-c*h)) := by
  intro R
  let D := fun a : ℝ => (a+h)^k-a^k
  have hd (a : ℝ) (ha : 0<a) : HasDerivAt D (k*(a+h)^(k-1)-k*a^(k-1)) a := by
    simpa [D, Function.comp_def, Pi.sub_def] using ((Real.hasDerivAt_rpow_const (p:=k) (Or.inl (show a+h≠0 by positivity))).comp a
      ((hasDerivAt_id a).add_const h)).sub (Real.hasDerivAt_rpow_const (Or.inl ha.ne'))
  have hcont : ContinuousOn D (Ioi 0) := fun a ha => (hd a ha).continuousAt.continuousWithinAt
  have eqR (a : ℝ) : R a = Real.exp (-c*D a) := weibull_residual_survival ..
  refine ⟨fun hgt => ?_,fun hlt => ?_,?_⟩
  · have strict : StrictMonoOn D (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _) hcont
      intro a ha
      rw [isOpen_Ioi.interior_eq] at ha
      rw [(hd a ha).deriv]
      apply sub_pos.mpr
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) (by linarith) (by linarith)) hk
    intro a ha b hb hab
    rw [eqR,eqR,Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left (strict ha hb hab) (by linarith)
  · have strict : StrictAntiOn D (Ioi 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi _) hcont
      intro a ha
      rw [isOpen_Ioi.interior_eq] at ha
      rw [(hd a ha).deriv]
      apply sub_neg.mpr
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha (by linarith) (by linarith)) hk
    intro a ha b hb hab
    rw [eqR,eqR,Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left (strict ha hb hab) (by linarith)
  · rintro rfl a
    simp [eqR,D]

/-- Marginal survival and independence describe the iid Weibull observations
on their original space without assuming positivity or nonexplosion. -/
theorem weibull_clock_good_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (W i))
    (hi : iIndepFun W P) (c k : ℝ) (hk : 0<k)
    (ht : ∀ i t, 0≤t → P.real {ω | t<W i ω} = weibullSurvival c k t) :
    ∀ᵐ ω ∂P, (∀ i, 0<W i ω) ∧ ∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun i => W i ω) n := by
  have mass (i : ℕ) (t : ℝ) (h : 0≤t) : P {ω | t<W i ω} = ENNReal.ofReal (weibullSurvival c k t) := by
    rw [← ht i t h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hp (i : ℕ) : ∀ᵐ ω ∂P, 0<W i ω := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hm i))).mpr
    simp [mass i 0 le_rfl,weibullSurvival,Real.zero_rpow hk.ne']
  have exceed (M : ℕ) : ∀ᵐ ω ∂P, ∃ i, (M:ℝ)<W i ω := by
    let A := fun i => {ω | (M:ℝ)<W i ω}
    have hmA (i : ℕ) : MeasurableSet (A i) := measurableSet_lt measurable_const (hm i)
    have hiA : iIndepSet A P := (iIndepSet_iff_meas_biInter hmA).mpr fun s =>
      hi.measure_inter_preimage_eq_mul s (sets:=fun _ => Ioi (M:ℝ)) (fun _ _ => measurableSet_Ioi)
    have htop : (∑' i, P (A i))=⊤ := by
      simp only [A,mass _ _ (Nat.cast_nonneg M)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp [weibullSurvival,Real.exp_pos])
    have full := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hmA)).mpr
      (measure_limsup_eq_one hmA hiA htop)
    filter_upwards [full] with ω hω
    exact (mem_limsup_iff_frequently_mem.mp hω).exists
  filter_upwards [ae_all_iff.mpr hp,ae_all_iff.mpr exceed] with ω pos ex
  refine ⟨pos,fun x => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt x
  obtain ⟨i,hi⟩ := ex M
  refine ⟨i+1,(hM.trans hi).trans_le ?_⟩
  exact Finset.single_le_sum (f:=fun j => W j ω) (fun j _ => (pos j).le) (Finset.mem_range.mpr (Nat.lt_succ_self i))

end ProSto.Poisson
