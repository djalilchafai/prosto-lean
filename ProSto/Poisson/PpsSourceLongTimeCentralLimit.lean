import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.PpsLongTimePoissonLimit

/-! `pps-lgn-tlc`: identify the actual fluctuation law of the source waiting
construction with the Poisson characteristic-function calculation. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonFluctuation (E : ℕ → Ω → ℝ) (rate : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt t * ((sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ) - rate)

theorem sourcePoissonFluctuation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) (ht : 0 < t) :
    P.map (sourcePoissonFluctuation E rate t) =
      (longTimePoissonFluctuationLaw rate t : Measure ℝ) := by
  have htR : (0 : ℝ) < t := ht
  have ht0 : (0 : ℝ) ≤ t := htR.le
  have hcount : Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) :=
    (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hE)
  have hreal : Measurable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hcount
  have hc := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht0
  have hcR : P.map (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) =
      Po(ℝ, Real.toNNReal (rate*t)) := by
    rw [show (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) =
      (fun n : ℕ => (n : ℝ)) ∘ (fun ω => sourcePoissonCount (fun i => E i ω) t) from rfl,
      ← Measure.map_map (μ := P) (g := fun n : ℕ => (n : ℝ)) (by fun_prop) hcount,
      hc.map_eq]
    simp only [Real.toNNReal_of_nonneg (mul_nonneg hr.le ht0)]
    rfl
  have he (x : ℝ) : Real.sqrt (t : ℝ) * (x/(t : ℝ)-rate) =
      (x-rate*t)/Real.sqrt t := by
    have hs := Real.sq_sqrt (le_of_lt htR)
    have hs0 := ne_of_gt (Real.sqrt_pos.mpr htR)
    field_simp
    rw [hs]
  unfold sourcePoissonFluctuation longTimePoissonFluctuationLaw
  rw [dite_eq_left htR]
  change P.map (fun ω => Real.sqrt (t : ℝ) *
    ((sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ)-rate)) =
    (Po(ℝ, Real.toNNReal (rate*t))).map (fun x : ℝ => (x-rate*t)/Real.sqrt t)
  simp_rw [he]
  rw [← hcR, Measure.map_map (by fun_prop) hreal]
  rfl

theorem sourcePoisson_count_centralLimit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Tendsto (fun t : ℝ≥0 => (P.map (sourcePoissonFluctuation E rate t)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) := by
  have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim := (tendsto_longTimePoisson_law_atTop rate hr.le).comp hc
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (Subtype.ext (sourcePoissonFluctuation_law P E hE rate hr hlaw hind t ht)).symm

end ProSto.Poisson
