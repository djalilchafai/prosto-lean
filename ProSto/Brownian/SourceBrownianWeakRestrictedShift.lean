import ProSto.Brownian.FilteredStationaryShiftPathLaw

/-! Deterministic full-path weak Markov factorization, including null past
events. The preceding stages derive the entire-path contract from the original
individual increment laws, adaptation, and independence from the supplied past. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem filtered_stationary_weak_restricted_shift
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω - B s ω) = ν (t-s))
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    (P.restrict A).map (sourceBrownianDeterministicShift B s) =
      P A • P.map (sourceBrownianDeterministicShift B 0) := by
  by_cases hpos : P A = 0
  · rw [Measure.restrict_eq_zero.mpr hpos, Measure.map_zero, hpos, zero_smul]
  · have hh := filtered_stationary_shift_path_law P F B hadapt ν hind hlaw s A hA hpos
    have hf : Measurable (sourceBrownianDeterministicShift B s) :=
      Measurable.of_eval fun t => ((hadapt _).mono (F.le _) le_rfl).sub
        ((hadapt _).mono (F.le _) le_rfl)
    have he := congrArg (fun μ : Measure (ℝ≥0 → V) => P A • μ) hh
    change P A • (((P A)⁻¹ • P.restrict A).map (sourceBrownianDeterministicShift B s)) = _ at he
    rw [Measure.map_smul _ hf.aemeasurable.restrict, smul_smul,
      ENNReal.mul_inv_cancel hpos (measure_ne_top P A), one_smul] at he
    exact he

end ProSto.Brownian
