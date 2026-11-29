import ProSto.Poisson.InsuranceNestedTimeCountermodel

/-! Genuine original insurance model with a zero claim atom. Two independent
 iid Exp(1) arrays give the waits and thresholded claims. Claims are 0 or1,
 with mean/second moment q=exp(-1), variance q(1-q)>0. No stronger nonzero-claim
 premise is substituted into exam2025:105–119. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson.InsuranceFortuneZeroClaimModel
open InsuranceFortuneSignedCounterexample

def mark : ℝ → ℝ := (Ioi 1).indicator (fun _ => 1)
def C (i : ℕ) (ω : Ω) : ℝ := mark (V i ω)
def q : ℝ := Real.exp (-1)

@[fun_prop] theorem mark_measurable : Measurable mark :=
  measurable_const.indicator measurableSet_Ioi

@[fun_prop] theorem C_measurable (i : ℕ) : Measurable (C i) :=
  mark_measurable.comp ((measurable_pi_apply i).comp measurable_snd)

theorem q_bounds : 0<q ∧ q<1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem C_zero_iff (i : ℕ) (ω : Ω) : C i ω=0 ↔ V i ω≤1 := by
  by_cases h : 1<V i ω
  · simp [C,mark,h,not_le.mpr h]
  · simp [C,mark,h,not_lt.mp h]

theorem C_square (i : ℕ) (ω : Ω) : (C i ω)^2=C i ω := by
  by_cases h : 1<V i ω <;> simp [C,mark,h]

theorem claim_positive_atom_probability : P {ω | 1<V 0 ω}=ENNReal.ofReal q := by
  have hv : Measurable (V 0) := (measurable_pi_apply 0).comp measurable_snd
  have hh := congrArg (fun μ : Measure ℝ => μ (Ioi 1)) (vLaw 0).map_eq
  rw [Measure.map_apply hv measurableSet_Ioi] at hh
  change P {ω | 1<V 0 ω} = _ at hh
  rw [hh,ExponentialMemorylessnessForward.expMeasure_tail (by norm_num) (by norm_num)]
  simp [q]

theorem zero_claim_atom_probability : P {ω | C 0 ω=0}=ENNReal.ofReal (1-q) := by
  have hs : {ω | C 0 ω=0} = {ω | 1<V 0 ω}ᶜ := by ext ω; simp [C_zero_iff]
  have hv : Measurable (V 0) := (measurable_pi_apply 0).comp measurable_snd
  rw [hs,measure_compl (measurableSet_lt measurable_const hv) (measure_ne_top _ _),
    measure_univ,claim_positive_atom_probability]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub]
  exact q_bounds.1.le

theorem claim_mean : (∫ ω,C 0 ω ∂P)=q := by
  have he : C 0 = {ω | 1<V 0 ω}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases h : 1<V 0 ω <;> simp [C,mark,h]
  have hv : Measurable (V 0) := (measurable_pi_apply 0).comp measurable_snd
  rw [he,integral_indicator (measurableSet_lt measurable_const hv),setIntegral_const]
  simp [measureReal_def,claim_positive_atom_probability,ENNReal.toReal_ofReal q_bounds.1.le]

theorem original_model : InsurancePoissonRuinDriftModel P E C 1 q q 0 1 := by
  have hvi : iIndepFun V P := (iIndepFun_iff_hasLaw_Pi_infinitePi vLaw vArray.aemeasurable).mpr vArray
  have hci : iIndepFun C P := hvi.comp (fun _ : ℕ => mark) (fun _ => mark_measurable)
  have hL2 : MemLp (C 0) 2 P := MemLp.of_bound (C_measurable 0).aestronglyMeasurable 1 (by
    filter_upwards with ω
    by_cases h : 1<V 0 ω <;> simp [C,mark,h])
  have hs : (∫ ω,(C 0 ω)^2 ∂P)=q := by
    simpa only [C_square] using claim_mean
  have hv : 0<q-q^2 := by nlinarith [q_bounds.1,q_bounds.2]
  have hi : IndepFun (fun ω => fun i => C i ω)
      (fun ω => sourcePoissonPath (fun i => E i ω)) P := by
    have hi0 : IndepFun (fun ω : Ω => ω.2) (fun ω : Ω => ω.1) P :=
      (indepFun_prod (X:=id) (Y:=id) measurable_id measurable_id).symm
    exact hi0.comp (show Measurable (fun a : ℕ → ℝ => fun i => mark (a i)) by fun_prop)
      measurable_sourcePoissonPath
  exact ⟨originalModel.wait_measurable,C_measurable,by norm_num,eLaw,originalModel.wait_independent,
    hci,fun i => ((vLaw i).identDistrib (vLaw 0)).comp mark_measurable,hL2,claim_mean,hs,hv,hi,
    by norm_num,by norm_num⟩

end ProSto.Poisson.InsuranceFortuneZeroClaimModel
