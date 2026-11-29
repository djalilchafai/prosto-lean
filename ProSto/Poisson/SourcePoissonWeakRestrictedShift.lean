import ProSto.Poisson.PpsWeakMarkovFullSourceTheorem
import ProSto.Poisson.SourcePoissonNaturalFiltration

/-! Source `strong:markov:pp`: the deterministic weak-Markov factorization
for every event in the exact natural past, in raw measure form. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_weak_restricted_shift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[sourcePoissonIidPastSigma E s] A) :
    (P.restrict A).map (sourcePoissonIidShift E s) = P A • sourcePoissonProcessLaw rate := by
  have hf : Measurable (sourcePoissonIidShift E s) :=
    (measurable_sourcePoissonShiftedPath s).comp (Measurable.of_eval hE)
  have hi := (Indep_iff _ _ P).mp
    (sourcePoisson_iid_shifted_independent_naturalPast P E hE rate hr hlaw hind s)
  ext D hD
  rw [Measure.map_apply hf hD, Measure.restrict_apply (hD.preimage hf), Measure.smul_apply]
  have hpre : MeasurableSet[MeasurableSpace.comap (sourcePoissonIidShift E s) inferInstance]
      ((sourcePoissonIidShift E s) ⁻¹' D) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨D, hD, rfl⟩
  have hm := hi _ A hpre hA
  have hl : P ((sourcePoissonIidShift E s) ⁻¹' D) = sourcePoissonProcessLaw rate D := by
    rw [← Measure.map_apply hf hD, (sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s).map_eq]
  simpa only [hl, smul_eq_mul, mul_comm] using hm

end ProSto.Poisson
