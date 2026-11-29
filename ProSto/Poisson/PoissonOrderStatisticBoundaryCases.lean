import ProSto.Poisson.PoissonCountConditionalOrderLaw

/-! Empty order statistics, zero initial arrival, and the meaningful
zero-time count-conditioning case. Positive count events at time zero have
zero probability; no conditional probability law is asserted on them. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonUniformOrderStatisticLaw_zero (t : ℝ) :
    poissonUniformOrderStatisticLaw 0 t = Measure.dirac (fun _ : Fin 0 => (0 : ℝ)) := by
  rw [poissonUniformOrderStatisticLaw, Measure.pi_of_empty _ (fun _ => 0),
    Measure.map_dirac' (poissonUniformSort_measurable 0)]
  congr 1

theorem sourcePoisson_initial_arrival_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) :
    HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) 0) (Measure.dirac 0) P := by
  have he : (fun ω => sourcePoissonArrival (fun k => E k ω) 0) = fun _ : Ω => (0 : ℝ) := by
    funext ω
    simp [sourcePoissonArrival]
  rw [he]
  exact ⟨measurable_const.aemeasurable, by simp⟩

theorem sourcePoisson_count_zero_conditional_empty_order_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = 0}).map
      (fun ω (i : Fin 0) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        poissonUniformOrderStatisticLaw 0 t := by
  have hn : P {ω | sourcePoissonCount (fun k => E k ω) t = 0} ≠ 0 := by
    intro he
    have h := sourcePoisson_count_zero_probability P E rate hr hlaw hind t ht
    rw [he, ENNReal.toReal_zero] at h
    exact (Real.exp_pos _).ne' h.symm
  let : IsProbabilityMeasure (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = 0}) :=
    cond_isProbabilityMeasure hn
  have he : (fun ω (i : Fin 0) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      fun _ : Ω => fun _ : Fin 0 => (0 : ℝ) := by
    funext ω
    exact Subsingleton.elim _ _
  rw [he, Measure.map_const, measure_univ, one_smul, poissonUniformOrderStatisticLaw_zero]

theorem sourcePoisson_count_conditional_order_law_nonnull
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : 0 < t ∨ n = 0) :
    (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        poissonUniformOrderStatisticLaw n t := by
  rcases hn with hp | rfl
  · exact sourcePoisson_count_conditional_order_law P E hE rate hr hlaw hind n t hp
  · exact sourcePoisson_count_zero_conditional_empty_order_law P E rate hr hlaw hind t ht

theorem sourcePoisson_positive_count_at_zero_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P {ω | sourcePoissonCount (fun k => E k ω) 0 = n+1} = 0 := by
  have h := sourcePoisson_count_atom_probability P E hE rate hr hlaw hind 0 le_rfl (n+1)
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_pow (by omega : n+1 ≠ 0), zero_div] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top P _)

end ProSto.Poisson
