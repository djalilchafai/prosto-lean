import ProSto.Poisson.BernoulliPoissonSourceBinomialLimit
import ProSto.Poisson.BernoulliPoissonSourceFloorIntervals
import Mathlib.MeasureTheory.Constructions.Pi

/-! The joint increment-law limit in `th:ber-poi`. Zero-length intervals
are exact Dirac laws; every other interval uses the scalar rare-event limit.
Finite products and the countable-law criterion give actual weak convergence. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

def sourceBernoulliFiniteIncrementLaw {k : ℕ} (t : Fin (k+1) → ℝ)
    (p : ℕ → unitInterval) (n : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi (fun i : Fin k => Bin(sourceBernoulliFloorInterval (t i.castSucc) (t i.succ) n, p n))

def sourcePoissonFiniteIncrementLaw {k : ℕ} (t : Fin (k+1) → ℝ) (rate : ℝ) : Measure (Fin k → ℕ) :=
  Measure.pi (fun i : Fin k => poissonMeasure (Real.toNNReal (rate*(t i.succ-t i.castSucc))))

instance sourceBernoulliFiniteIncrementLaw_probability {k : ℕ} (t : Fin (k+1) → ℝ)
    (p : ℕ → unitInterval) (n : ℕ) : IsProbabilityMeasure (sourceBernoulliFiniteIncrementLaw t p n) := by
  unfold sourceBernoulliFiniteIncrementLaw
  infer_instance

instance sourcePoissonFiniteIncrementLaw_probability {k : ℕ} (t : Fin (k+1) → ℝ) (rate : ℝ) :
    IsProbabilityMeasure (sourcePoissonFiniteIncrementLaw t rate) := by
  unfold sourcePoissonFiniteIncrementLaw
  infer_instance

theorem sourceBernoulliPoisson_increment_atom_limit {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht0 : t 0 = 0) (ht : Monotone t) (p : ℕ → unitInterval) (rate : ℝ) (hr : 0 < rate)
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    (i : Fin k) (m : ℕ) :
    Tendsto (fun n => (Bin(sourceBernoulliFloorInterval (t i.castSucc) (t i.succ) n, p n) {m}).toReal)
      atTop (𝓝 ((poissonMeasure (Real.toNNReal (rate*(t i.succ-t i.castSucc))) {m}).toReal)) := by
  have hst : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hs : 0 ≤ t i.castSucc := by simpa only [ht0] using ht (Fin.zero_le i.castSucc)
  by_cases he : t i.castSucc = t i.succ
  · simp only [← he, sourceBernoulliFloorInterval, Nat.sub_self, binomial_zero,
      sub_self, mul_zero, Real.toNNReal_zero]
    have hz : (poissonMeasure 0 {m}).toReal = ((Measure.dirac (0 : ℕ)) {m}).toReal := by
      change (poissonMeasure 0).real {m} = _
      rw [poissonMeasure_real_singleton]
      cases m <;> simp
    rw [hz]
    exact tendsto_const_nhds
  · have hlt : t i.castSucc < t i.succ := lt_of_le_of_ne hst he
    have ha : 0 < rate*(t i.succ-t i.castSucc) := mul_pos hr (sub_pos.mpr hlt)
    apply sourceRareEvent_binomial_atom_probability _ p _ ha
      (sourceBernoulliFloorInterval_atTop _ _ hs hlt)
    simpa only [mul_comm] using sourceBernoulliFloorInterval_rate _ _ hs hst p rate hp

theorem sourceBernoulliPoisson_finite_increment_limit {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht0 : t 0 = 0) (ht : Monotone t) (p : ℕ → unitInterval) (rate : ℝ) (hr : 0 < rate)
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n => (sourceBernoulliFiniteIncrementLaw t p n).toProbabilityMeasure) atTop
      (𝓝 (sourcePoissonFiniteIncrementLaw t rate).toProbabilityMeasure) := by
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak _ _).mp
  apply (ProSto.Appendices.sourceTotalVariation_convergence_three _ _).1.mpr
  intro a
  simp only [sourceBernoulliFiniteIncrementLaw, sourcePoissonFiniteIncrementLaw,
    Measure.pi_singleton, ENNReal.toReal_prod]
  exact tendsto_finsetProd Finset.univ (fun i _ =>
    sourceBernoulliPoisson_increment_atom_limit t ht0 ht p rate hr hp i (a i))

end ProSto.Poisson
