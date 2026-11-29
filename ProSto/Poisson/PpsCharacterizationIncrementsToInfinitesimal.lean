import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Poisson.PpsCharacterizationInfinitesimalExpansion

/-! Source `pps-carac` (ii) ⇒ (iii): actual Poisson increment laws give
exact zero/one atom probabilities independent of the base time. Derivatives
of the exponential give the source uniform small-o expansions. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem pps_source_poisson_increment_atom_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hII : PpsSourcePoissonIncrements P N rate) (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) (k : ℕ) :
    (P {ω | N ω (t+ε) - N ω t = k}).toReal =
      Real.exp (-rate*ε) * (rate*ε)^k / (k.factorial : ℝ) := by
  have h := (hII.2 t (t+ε) ht (by linarith)).measureReal_eq
    (p := fun x : ℕ => x = k) MeasurableSet.of_discrete
  change (P {ω | N ω (t+ε) - N ω t = k}).toReal =
    (poissonMeasure (Real.toNNReal (rate*((t+ε)-t)))).real {k} at h
  rw [h, poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hr.le (by linarith))]
  rw [show (t+ε)-t = ε by ring, neg_mul]

theorem pps_source_poisson_increments_implies_infinitesimal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hII : PpsSourcePoissonIncrements P N rate) :
    PpsSourceInfinitesimalBernoulli P N rate := by
  refine ⟨hII.1, ?_, ?_⟩
  · intro η hη
    filter_upwards [(poisson_zero_probability_first_order rate).tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 hη), self_mem_nhdsWithin] with ε hsmall hε
    have hεpos : 0 < ε := hε
    intro t ht
    have hzero : ppsIncrementZeroProbability P (fun t ε ω => N ω (t+ε)-N ω t) t ε =
        Real.exp (-rate*ε) := by
      unfold ppsIncrementZeroProbability ppsRealIncrementAtomProbability
      rw [pps_source_poisson_increment_atom_probability P N rate hr hII t ε ht hεpos 0]
      simp
    rw [hzero]
    simpa only [Real.dist_eq, sub_zero] using hsmall
  · intro η hη
    filter_upwards [(poisson_one_probability_first_order rate).tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 hη), self_mem_nhdsWithin] with ε hsmall hε
    have hεpos : 0 < ε := hε
    intro t ht
    have hone : ppsIncrementOneProbability P (fun t ε ω => N ω (t+ε)-N ω t) t ε =
        rate*ε*Real.exp (-rate*ε) := by
      unfold ppsIncrementOneProbability ppsRealIncrementAtomProbability
      rw [pps_source_poisson_increment_atom_probability P N rate hr hII t ε ht hεpos 1]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    rw [hone]
    simpa only [Real.dist_eq, sub_zero] using hsmall

end ProSto.Poisson
