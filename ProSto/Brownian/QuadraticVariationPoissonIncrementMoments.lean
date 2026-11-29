import ProSto.Brownian.QuadraticVariationPoissonModel

/-! All increment-only moment and stationarity hypotheses of the English
remark are derived for the actual compensated Poisson process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

instance qvCenteredPoissonLaw_probability (h : ℝ≥0) : IsProbabilityMeasure (qvCenteredPoissonLaw h) := by
  unfold qvCenteredPoissonLaw realPoissonUnitLaw
  infer_instance

theorem qvCenteredPoissonLaw_memLp_four (h : ℝ≥0) : MemLp (id : ℝ → ℝ) 4 (qvCenteredPoissonLaw h) := by
  haveI : IsProbabilityMeasure (realPoissonUnitLaw h) := by unfold realPoissonUnitLaw;infer_instance
  have hl : HasLaw (fun x : ℝ => x-(h:ℝ)) (qvCenteredPoissonLaw h) (realPoissonUnitLaw h) := ⟨by fun_prop,rfl⟩
  have hid : HasLaw (id : ℝ → ℝ) (qvCenteredPoissonLaw h) (qvCenteredPoissonLaw h) := ⟨measurable_id.aemeasurable,Measure.map_id⟩
  exact (hl.identDistrib hid).memLp_iff.mp ((qvPoisson_memLp_four h).sub (memLp_const _))

theorem qvCenteredPoissonLaw_mean (h : ℝ≥0) : (∫ x : ℝ,x ∂qvCenteredPoissonLaw h)=0 := by
  haveI : IsProbabilityMeasure (realPoissonUnitLaw h) := by unfold realPoissonUnitLaw;infer_instance
  rw [qvCenteredPoissonLaw,integral_map (by fun_prop) (by fun_prop),
    integral_sub (show Integrable (fun x : ℝ => x) (realPoissonUnitLaw h) from integrable_id_realPoissonUnitLaw h) (integrable_const _),
    integral_id_realPoissonUnitLaw,integral_const]
  simp

theorem qvCenteredPoissonLaw_variance (h : ℝ≥0) : Var[id;qvCenteredPoissonLaw h]=(h:ℝ) := by
  haveI : IsProbabilityMeasure (realPoissonUnitLaw h) := by unfold realPoissonUnitLaw;infer_instance
  have hl : HasLaw (fun x : ℝ => x-(h:ℝ)) (qvCenteredPoissonLaw h) (realPoissonUnitLaw h) := ⟨by fun_prop,rfl⟩
  rw [← hl.variance_eq,variance_sub_const (X := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
  exact poissonBus_real_poisson_variance h

theorem qvCompensatedPoisson_increment_memLp_four (s t : ℝ≥0) (hst : s ≤ t) :
    MemLp (fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω) 4 qvPoissonProbability :=
  (qvCompensatedPoisson_increment_hasLaw s t hst).memLp (qvCenteredPoissonLaw_memLp_four (t-s))

theorem qvCompensatedPoisson_increment_mean (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω,qvCompensatedPoisson t ω-qvCompensatedPoisson s ω ∂qvPoissonProbability)=0 :=
  (qvCompensatedPoisson_increment_hasLaw s t hst).integral_eq.trans (qvCenteredPoissonLaw_mean (t-s))

theorem qvCompensatedPoisson_increment_variance (s t : ℝ≥0) (hst : s ≤ t) :
    Var[(fun ω => qvCompensatedPoisson t ω-qvCompensatedPoisson s ω);qvPoissonProbability]=(t:ℝ)-(s:ℝ) := by
  rw [(qvCompensatedPoisson_increment_hasLaw s t hst).variance_eq,qvCenteredPoissonLaw_variance,NNReal.coe_sub hst]

theorem qvCompensatedPoisson_stationary (s h : ℝ≥0) :
    IdentDistrib (fun ω => qvCompensatedPoisson (s+h) ω-qvCompensatedPoisson s ω)
      (fun ω => qvCompensatedPoisson h ω-qvCompensatedPoisson 0 ω) qvPoissonProbability qvPoissonProbability := by
  have hs := qvCompensatedPoisson_increment_hasLaw s (s+h) (le_add_of_nonneg_right h.property)
  have h0 := qvCompensatedPoisson_increment_hasLaw 0 h bot_le
  simp only [add_tsub_cancel_left,tsub_zero] at hs h0
  exact hs.identDistrib h0

end ProSto.Brownian
