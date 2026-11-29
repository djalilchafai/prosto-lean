import ProSto.Poisson.WeibullRenewalCountMemory
import ProSto.Poisson.ExponentialLawFromSurvival
import ProSto.Poisson.ExponentialMeasureMemoryless

/-! The Weibull renewal model in ch-poisson.tex, lines 251–254. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- A real future wait conditioned on survival to age a has the Weibull
residual probability, on the observation's original probability space. -/
theorem source_weibull_residual_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ) (hm : Measurable W) (c k : ℝ)
    (ht : ∀ t, 0≤t → P.real {ω | t<W ω}=weibullSurvival c k t) (a h : ℝ) (ha : 0≤a) (hh : 0≤h) :
    (P[|{ω | a<W ω}]).real {ω | a+h < W ω} = Real.exp (-c*((a+h)^k-a^k)) := by
  have hsub : {ω | a+h<W ω} ⊆ {ω | a<W ω} := fun ω hw => lt_of_le_of_lt (le_add_of_nonneg_right hh) hw
  rw [measureReal_def,cond_apply' (measurableSet_lt measurable_const hm) P,inter_eq_right.mpr hsub,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,ht a ha,ht (a+h) (add_nonneg ha hh),
    ← weibull_residual_survival]
  ring

/-- At the actual nth jump the count becomes n and holds until the next jump.
The new holding time is independent of the full finite waiting history,
and has the same Weibull survival at every jump. -/
theorem source_weibull_renewal_jump_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (W i))
    (hi : iIndepFun W P) (c k : ℝ) (hk : 0<k)
    (ht : ∀ i t, 0≤t → P.real {ω | t<W i ω} = weibullSurvival c k t) :
    (∀ n, IndepFun (fun ω (i : Fin n) => W i ω) (W n) P ∧
      ∀ t, 0≤t → P.real {ω | t<W n ω} = weibullSurvival c k t) ∧
    ∀ᵐ ω ∂P, let w := fun i => W i ω
      (∀ x : ℝ, ∃ n, x<sourcePoissonArrival w n) ∧
      ∀ n, sourcePoissonCount w (sourcePoissonArrival w n) = n ∧
        sourcePoissonArrival w (n+1)-sourcePoissonArrival w n = w n ∧
        ∀ t, 0≤t → (sourcePoissonCount w t = n ↔
          sourcePoissonArrival w n ≤ t ∧ t < sourcePoissonArrival w (n+1)) := by
  constructor
  · intro n
    refine ⟨?_,ht n⟩
    let f := fun (v : Finset.range n → ℝ) (i : Fin n) => v ⟨i,Finset.mem_range.mpr i.isLt⟩
    have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    let j : ({n} : Finset ℕ) := ⟨n,by simp⟩
    exact (hi.indepFun_finset (Finset.range n) {n} (by simp) hm).comp hf (measurable_pi_apply j)
  · filter_upwards [weibull_clock_good_ae P W hm hi c k hk ht] with ω hw
    let w := fun i => W i ω
    refine ⟨hw.2,fun n => ?_⟩
    have hn : 0 ≤ sourcePoissonArrival w n := Finset.sum_nonneg (fun i _ => (hw.1 i).le)
    have br := fun t ht => sourcePoissonCount_eq_iff_bracket w t ht hw.1 hw.2 n
    exact ⟨(br _ hn).mpr ⟨le_rfl,sourcePoissonArrival_strictMono w hw.1 (Nat.lt_succ_self n)⟩,
      by rw [sourcePoissonArrival_succ,add_sub_cancel_left],br⟩

/-- At shape one the genuine waits are exponential, the count has the Poisson
process law, and its shifted increment path is independent of the past. -/
theorem source_weibull_shape_one_poisson {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (W i))
    (hi : iIndepFun W P) (c : ℝ) (hc : 0<c)
    (ht : ∀ i t, 0≤t → P.real {ω | t<W i ω}=weibullSurvival c 1 t) :
    (∀ i, HasLaw (W i) (expMeasure c) P) ∧
      HasLaw (sourcePoissonIidPath W) (sourcePoissonProcessLaw c) P ∧
      ∀ s, IndepFun (sourcePoissonIidShift W s) (sourcePoissonIidPast W s) P := by
  have good := weibull_clock_good_ae P W hm hi c 1 (by norm_num) ht
  have law (i : ℕ) : HasLaw (W i) (expMeasure c) P := by
    have : IsProbabilityMeasure (P.map (W i)) := (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
    refine ⟨(hm i).aemeasurable,ExponentialLawFromSurvival.eq_expMeasure_of_survival_tails _ ?_ c hc ?_⟩
    · rw [Measure.map_apply (hm i) measurableSet_Iio]
      have hpos : ∀ᵐ ω ∂P, 0 ≤ W i ω := good.mono fun ω h => (h.1 i).le
      simpa only [not_le,Set.preimage,Set.mem_Iio] using ae_iff.mp hpos
    · intro t h
      rw [Measure.map_apply (hm i) measurableSet_Ioi,ExponentialMeasureMemoryless.expMeasure_tail_formula _ hc _ h]
      have he := congrArg ENNReal.ofReal (ht i t h)
      change P {ω | t<W i ω} = _
      simpa [weibullSurvival,measureReal_def] using he
  exact ⟨law,sourcePoisson_iid_path_law P W hm c hc law hi,sourcePoisson_iid_shifted_independent_past P W hm c hc law hi⟩

end ProSto.Poisson
