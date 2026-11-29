import ProSto.Poisson.SourcePoissonWeakRestrictedShift
import ProSto.Poisson.PoissonStoppingDyadicApproximation
import ProSto.Poisson.SourcePoissonStoppedPath

/-! Source `strong:markov:pp`: countable-grid weak-Markov factorization.
The localized past events and the entire shifted-path law are derived from
the original waiting construction and actual stopping-time condition. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_dyadic_shift_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A)
    (n : ℕ) :
    (P.restrict (A ∩ {ω | T ω < ∞})).map
      (sourcePoissonStoppedShift E (poissonStoppingDyadic T n)) =
        P (A ∩ {ω | T ω < ∞}) • sourcePoissonProcessLaw rate := by
  classical
  let ℱ := sourcePoissonNaturalFiltration E hE
  let C := poissonStoppingDyadicCell T n
  let s := fun k => poissonDyadicTime n (k+1)
  let f := sourcePoissonStoppedShift E (poissonStoppingDyadic T n)
  have hstop := poissonStoppingDyadic_isStoppingTime ℱ T hT n
  have hf : Measurable f := measurable_sourcePoissonStoppedShift E hE _ hstop.measurable'
  have hC (k : ℕ) : MeasurableSet (C k) := by
    apply ℱ.le (s k)
    simpa only [Set.univ_inter] using poissonStoppingDyadicCell_past ℱ T hT Set.univ MeasurableSet.univ n k
  have hAC (k : ℕ) : MeasurableSet (A ∩ C k) := hA.1.inter (hC k)
  have hACpast (k : ℕ) : MeasurableSet[sourcePoissonIidPastSigma E (s k)] (A ∩ C k) :=
    poissonStoppingDyadicCell_past ℱ T hT A hA n k
  have hdis : Pairwise (Disjoint on C) := poissonStoppingDyadicCell_disjoint T n
  have hpoint (k : ℕ) (ω : Ω) (hω : ω ∈ C k) : f ω = sourcePoissonIidShift E (s k) ω :=
    sourcePoissonStoppedShift_at_finite_value E _ ω _ (poissonStoppingDyadic_on_cell T n k ω hω)
  have hApart : A ∩ {ω | T ω < ∞} = ⋃ k : ℕ, A ∩ C k := by
    rw [← poissonStoppingDyadicCell_union T n, Set.inter_iUnion]
  have hAdis : Pairwise (Disjoint on (fun k : ℕ => A ∩ C k)) := by
    intro k l hkl
    exact (hdis hkl).mono Set.inter_subset_right Set.inter_subset_right
  have hmass : P (A ∩ {ω | T ω < ∞}) = ∑' k : ℕ, P (A ∩ C k) := by
    rw [hApart, measure_iUnion hAdis hAC]
  ext D hD
  rw [Measure.map_apply hf hD, Measure.restrict_apply (hD.preimage hf), Measure.smul_apply]
  let R := fun k : ℕ => (sourcePoissonIidShift E (s k) ⁻¹' D) ∩ (A ∩ C k)
  have hR (k : ℕ) : MeasurableSet (R k) :=
    (hD.preimage ((measurable_sourcePoissonShiftedPath (s k)).comp (Measurable.of_eval hE))).inter (hAC k)
  have hRdis : Pairwise (Disjoint on R) := by
    intro k l hkl
    exact (hAdis hkl).mono Set.inter_subset_right Set.inter_subset_right
  have hevent : f ⁻¹' D ∩ (A ∩ {ω | T ω < ∞}) = ⋃ k : ℕ, R k := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, R]
    constructor
    · rintro ⟨hDω, hAω, hfin⟩
      have hmem : ω ∈ ⋃ k : ℕ, C k := by
        rw [poissonStoppingDyadicCell_union]
        exact hfin
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      exact ⟨k, by rw [← hpoint k ω hk]; exact hDω, hAω, hk⟩
    · rintro ⟨k, hDω, hAω, hk⟩
      exact ⟨by rw [hpoint k ω hk]; exact hDω, hAω, hk.2.trans ENNReal.coe_lt_top⟩
  rw [hevent, measure_iUnion hRdis hR]
  have hdet (k : ℕ) : Measurable (sourcePoissonIidShift E (s k)) :=
    (measurable_sourcePoissonShiftedPath (s k)).comp (Measurable.of_eval hE)
  have hfactor (k : ℕ) : P (R k) = P (A ∩ C k) * sourcePoissonProcessLaw rate D := by
    have he := congrArg (fun μ : Measure (ℝ≥0 → ℕ) => μ D)
      (sourcePoisson_weak_restricted_shift P E hE rate hr hlaw hind (s k) (A ∩ C k) (hACpast k))
    rw [Measure.map_apply (hdet k) hD,
      Measure.restrict_apply (hD.preimage (hdet k)), Measure.smul_apply] at he
    exact he
  simp_rw [hfactor]
  rw [ENNReal.tsum_mul_right, ← hmass]
  rfl

end ProSto.Poisson
