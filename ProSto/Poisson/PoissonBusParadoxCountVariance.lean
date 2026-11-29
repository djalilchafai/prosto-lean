import ProSto.Poisson.PpsPoissonUnitMoments
import ProSto.Poisson.PoissonCountMarginalFromArrivals

/-! The mathematical archived clause ch-poisson.tex:1178–1180: the random
selected index N_t has actual variance λt. The second factorial moment is
derived from the Poisson weights, not supplied as a moment assumption. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

private def busWeight (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)

private theorem bus_falling_summable_sum (r : ℝ≥0) :
    Summable (fun n : ℕ => busWeight r n*(n:ℝ)*((n:ℝ)-1)) ∧
      (∑' n : ℕ, busWeight r n*(n:ℝ)*((n:ℝ)-1))=(r:ℝ)^2 := by
  have he (n : ℕ) : busWeight r (n+2)*((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)=
      (Real.exp (-(r:ℝ))*(r:ℝ)^2)*((r:ℝ)^n/(n.factorial:ℝ)) := by
    simp only [busWeight,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    ring
  have htail : Summable (fun n : ℕ => busWeight r (n+2)*((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)) := by
    simp_rw [he]
    exact (Real.summable_pow_div_factorial (r:ℝ)).mul_left _
  have hs := (summable_nat_add_iff (f := fun n : ℕ => busWeight r n*(n:ℝ)*((n:ℝ)-1)) 2).mp htail
  refine ⟨hs,?_⟩
  have hhead : ∑ n ∈ Finset.range 2, busWeight r n*(n:ℝ)*((n:ℝ)-1)=0 := by
    norm_num [Finset.sum_range_succ,busWeight]
  rw [← hs.sum_add_tsum_nat_add 2,hhead,zero_add]
  simp_rw [he]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp (r:ℝ)).tsum_eq]
  change Real.exp (-(r:ℝ))*(r:ℝ)^2*NormedSpace.exp (r:ℝ)=(r:ℝ)^2
  rw [← Real.exp_eq_exp_ℝ]
  calc
    _ = (Real.exp (-(r:ℝ))*Real.exp (r:ℝ))*(r:ℝ)^2 := by ring
    _ = _ := by rw [← Real.exp_add]; simp

theorem poissonBus_real_poisson_second (r : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (realPoissonUnitLaw r) ∧
      (∫ x : ℝ, x^2 ∂realPoissonUnitLaw r)=(r:ℝ)^2+r := by
  have hN : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
    exact (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) (g := id)
      (by fun_prop) (by fun_prop)).mp (integrable_id_realPoissonUnitLaw r)
  have hs1 : Summable (fun n : ℕ => busWeight r n*(n:ℝ)) := by
    simpa [busWeight,Real.norm_eq_abs,abs_of_nonneg] using integrable_poissonMeasure_iff.mp hN
  have hsum1 : (∑' n : ℕ, busWeight r n*(n:ℝ))=(r:ℝ) := by
    have hh := integral_id_realPoissonUnitLaw r
    rw [realPoissonUnitLaw,integral_map (by fun_prop) (by fun_prop),integral_poissonMeasure] at hh
    exact hh
  have hfall := bus_falling_summable_sum r
  have he (n : ℕ) : busWeight r n*(n:ℝ)^2=
      busWeight r n*(n:ℝ)*((n:ℝ)-1)+busWeight r n*(n:ℝ) := by ring
  have hs2 : Summable (fun n : ℕ => busWeight r n*(n:ℝ)^2) := by
    simp_rw [he]
    exact hfall.1.add hs1
  have hI : Integrable (fun n : ℕ => (n:ℝ)^2) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [busWeight,Real.norm_eq_abs] using hs2
  constructor
  · exact (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
      (g := fun x : ℝ => x^2) (by fun_prop) (by fun_prop)).mpr hI
  · rw [realPoissonUnitLaw,integral_map (by fun_prop) (by fun_prop),integral_poissonMeasure]
    change (∑' n : ℕ, busWeight r n*(n:ℝ)^2)=(r:ℝ)^2+r
    simp_rw [he]
    rw [hfall.1.tsum_add hs1,hfall.2,hsum1]

theorem poissonBus_real_poisson_variance (r : ℝ≥0) :
    Var[id;realPoissonUnitLaw r]=(r:ℝ) := by
  letI : IsProbabilityMeasure (realPoissonUnitLaw r) := by unfold realPoissonUnitLaw; infer_instance
  have htwo : MemLp (id : ℝ → ℝ) 2 (realPoissonUnitLaw r) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (poissonBus_real_poisson_second r).1
  rw [variance_eq_sub htwo]
  change (∫ x : ℝ, x^2 ∂realPoissonUnitLaw r)-(∫ x : ℝ, x ∂realPoissonUnitLaw r)^2=(r:ℝ)
  rw [(poissonBus_real_poisson_second r).2,integral_id_realPoissonUnitLaw]
  ring

theorem poissonBus_count_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    Var[(fun ω => (sourcePoissonCount (fun i => E i ω) t:ℝ));P]=rate*t := by
  let r : ℝ≥0 := ⟨rate*t,mul_nonneg hr.le ht⟩
  have hc := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw r) (poissonMeasure r) :=
    ⟨by fun_prop,rfl⟩
  have hh := hcast.comp hc
  exact hh.variance_eq.trans (poissonBus_real_poisson_variance r)

end ProSto.Poisson
