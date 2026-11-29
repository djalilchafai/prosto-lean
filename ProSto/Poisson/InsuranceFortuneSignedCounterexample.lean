import ProSto.Poisson.InsuranceFortuneTrajectoriesFullSourceTheorem
import ProSto.Poisson.InsurancePoissonRuinDriftExponentialVariance
import Mathlib.Probability.Independence.InfinitePi
/-! Explicit source resolution for exam367–368 downward-jump wording,
read with the signed-claim qualification373–376. This is a genuine original
model: two independent iid Exp(1) arrays; claims are the negatives of the
second array, with mean−1, second moment2 and variance1. The actual first
jump is upward almost surely, from its actual left limit. No TeX is edited.
The corrected signed jump identity and affine geometry are the separately
accepted InsuranceFortuneTrajectories endpoints; global cadlag is a separate
continuation. No generic conditional negative-mark premise replaces this
actual primitive source counterexample. Unimported pending distinct review. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson.InsuranceFortuneSignedCounterexample
abbrev Ω := (ℕ → ℝ) × (ℕ → ℝ)
instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
def rowLaw : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
instance : IsProbabilityMeasure rowLaw := by unfold rowLaw; infer_instance
def P : Measure Ω := rowLaw.prod rowLaw
instance : IsProbabilityMeasure P := by unfold P; infer_instance
def E (i : ℕ) (ω : Ω) : ℝ := ω.1 i
def V (i : ℕ) (ω : Ω) : ℝ := ω.2 i
def X (i : ℕ) (ω : Ω) : ℝ := -ω.2 i

theorem eArray : HasLaw (Prod.fst : Ω → ℕ → ℝ) rowLaw P := measurePreserving_fst.hasLaw
theorem vArray : HasLaw (Prod.snd : Ω → ℕ → ℝ) rowLaw P := measurePreserving_snd.hasLaw
theorem eLaw (i : ℕ) : HasLaw (E i) (expMeasure 1) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw.comp eArray
theorem vLaw (i : ℕ) : HasLaw (V i) (expMeasure 1) P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw.comp vArray

theorem originalModel : InsurancePoissonRuinDriftModel P E X 1 (-1) 2 0 1 := by
  have he (i : ℕ) : Measurable (E i) := (measurable_pi_apply i).comp measurable_fst
  have hv (i : ℕ) : Measurable (V i) := (measurable_pi_apply i).comp measurable_snd
  have hx (i : ℕ) : Measurable (X i) := (hv i).neg
  have hei : iIndepFun E P := (iIndepFun_iff_hasLaw_Pi_infinitePi eLaw eArray.aemeasurable).mpr eArray
  have hvi : iIndepFun V P := (iIndepFun_iff_hasLaw_Pi_infinitePi vLaw vArray.aemeasurable).mpr vArray
  have hxi : iIndepFun X P := hvi.comp (fun (_ : ℕ) (x : ℝ) => -x) (fun _ => measurable_neg)
  have hL2 : MemLp (V 0) 2 P := (vLaw 0).memLp (insuranceRuinDrift_exp_memLp_two (by norm_num))
  have hmean : (∫ ω, X 0 ω ∂P) = -1 := by
    change (∫ ω, -(V 0 ω) ∂P) = -1
    rw [integral_neg]
    have hh := (vLaw 0).integral_eq.trans (integral_id_expMeasure (by norm_num : (0:ℝ)<1))
    norm_num at hh
    rw [hh]
  have hsecond : (∫ ω, (X 0 ω)^2 ∂P) = 2 := by
    have hh := (vLaw 0).integral_comp ((by fun_prop : Measurable (fun x : ℝ => x^2)).aestronglyMeasurable)
    have hs := insuranceRuinDrift_exp_second_moment (by norm_num : (0:ℝ)<1)
    simpa [X,V] using hh.trans hs
  have hr : IndepFun (fun ω : Ω => ω.2) (fun ω : Ω => ω.1) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  exact ⟨he,hx,by norm_num,eLaw,hei,hxi,
    fun i => ((vLaw i).identDistrib (vLaw 0)).comp measurable_neg,
    hL2.neg,hmean,hsecond,by norm_num,
    hr.comp (show Measurable (fun z : ℕ → ℝ => fun i => -z i) by fun_prop) measurable_sourcePoissonPath,
    by norm_num,by norm_num⟩

theorem actual_first_jump_upward :
    ∀ᵐ ω ∂P, ∃ u : ℝ≥0, (u:ℝ) = E 0 ω ∧
      Tendsto (insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) 0 1)
        (𝓝[Set.Iio u] u) (𝓝 (u:ℝ)) ∧
      (u:ℝ) < insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) 0 1 u := by
  filter_upwards [sourcePoisson_clock_good_ae P E 1 (by norm_num) eLaw originalModel.wait_independent,
    sourcePoisson_wait_positive_ae P V 1 (by norm_num) vLaw] with ω hclock hV
  let u : ℝ≥0 := ⟨sourcePoissonArrival (fun i => E i ω) 1,
    Finset.sum_nonneg (fun i _ => (hclock.1 i).le)⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · change sourcePoissonArrival (fun i => E i ω) 1 = E 0 ω
    simp [sourcePoissonArrival]
  · simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,zero_add,one_mul] using
      insuranceFortune_leftLimit_at_arrival (fun i => E i ω) (fun i => X i ω) 0 1 hclock.1 hclock.2 0
  · have hj := insuranceFortune_at_arrival (fun i => E i ω) (fun i => X i ω) 0 1 hclock.1 hclock.2 0
    change insuranceRuinFortune _ _ 0 1 u = _ at hj
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,zero_add,one_mul] at hj
    have hn : X 0 ω < 0 := neg_neg_of_pos (hV 0)
    linarith

/-- Formal counterexample to an unqualified probability-one downward-jump claim.
All original variance, iid, clock-independence and capital/premium hypotheses hold. -/
theorem literal_downward_first_jump_false :
    ¬ (∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u:ℝ) = E 0 ω →
      insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) 0 1 u ≤ (u:ℝ)) := by
  intro hd
  obtain ⟨ω, hup, hdown⟩ := (actual_first_jump_upward.and hd).exists
  obtain ⟨u, he, _, hlt⟩ := hup
  exact (not_le_of_gt hlt) (hdown u he)

end ProSto.Poisson.InsuranceFortuneSignedCounterexample
