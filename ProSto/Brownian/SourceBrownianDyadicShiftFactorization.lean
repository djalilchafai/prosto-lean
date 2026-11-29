import ProSto.Brownian.SourceBrownianWeakRestrictedShift
import ProSto.Brownian.SourceBrownianStoppedPath

/-! Source `strong:markov:bm`: countable-grid weak Markov factorization for
an arbitrary possibly infinite stopping time and the literal ambient stopping
sigma-algebra. The deterministic entire-path law is derived from the original
single-increment laws and independence in the imported stages. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem filtered_stationary_dyadic_shift_factorization
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω-B s ω) = ν (t-s))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A)
    (n : ℕ) :
    (P.restrict (A ∩ {ω | T ω < ∞})).map
      (sourceBrownianStoppedShift B (poissonStoppingDyadic T n)) =
        P (A ∩ {ω | T ω < ∞}) • P.map (sourceBrownianDeterministicShift B 0) := by
  classical
  let ℱ := F
  have hB (t : ℝ≥0) : Measurable (B t) := (hadapt t).mono (F.le t) le_rfl
  let C := poissonStoppingDyadicCell T n
  let s := fun k => poissonDyadicTime n (k+1)
  let f := sourceBrownianStoppedShift B (poissonStoppingDyadic T n)
  have hstop := poissonStoppingDyadic_isStoppingTime ℱ T hT n
  have hfuture := sourceBrownianStoppedFuture_dyadic_measurable B hB T hT.measurable' n
  have hf : Measurable f := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp hfuture).sub ((measurable_pi_apply 0).comp hfuture)
  have hC (k : ℕ) : MeasurableSet (C k) := by
    apply ℱ.le (s k)
    simpa only [Set.univ_inter] using poissonStoppingDyadicCell_past ℱ T hT Set.univ MeasurableSet.univ n k
  have hAC (k : ℕ) : MeasurableSet (A ∩ C k) := hA.1.inter (hC k)
  have hACpast (k : ℕ) : MeasurableSet[F (s k)] (A ∩ C k) :=
    poissonStoppingDyadicCell_past ℱ T hT A hA n k
  have hdis : Pairwise (Disjoint on C) := poissonStoppingDyadicCell_disjoint T n
  have hpoint (k : ℕ) (ω : Ω) (hω : ω ∈ C k) : f ω = sourceBrownianDeterministicShift B (s k) ω :=
    by
      have he := poissonStoppingDyadic_on_cell T n k ω hω
      funext t
      simp only [f, s, sourceBrownianStoppedShift, sourceBrownianStoppedFuture,
        sourceBrownianStoppedValue, he, ENNReal.coe_ne_top, ite_false,
        ENNReal.toNNReal_coe, add_zero, sourceBrownianDeterministicShift]
  have hApart : A ∩ {ω | T ω < ∞} = ⋃ k : ℕ, A ∩ C k := by
    rw [← poissonStoppingDyadicCell_union T n, Set.inter_iUnion]
  have hAdis : Pairwise (Disjoint on (fun k : ℕ => A ∩ C k)) := by
    intro k l hkl
    exact (hdis hkl).mono Set.inter_subset_right Set.inter_subset_right
  have hmass : P (A ∩ {ω | T ω < ∞}) = ∑' k : ℕ, P (A ∩ C k) := by
    rw [hApart, measure_iUnion hAdis hAC]
  ext D hD
  rw [Measure.map_apply hf hD, Measure.restrict_apply (hD.preimage hf), Measure.smul_apply]
  let R := fun k : ℕ => (sourceBrownianDeterministicShift B (s k) ⁻¹' D) ∩ (A ∩ C k)
  have hR (k : ℕ) : MeasurableSet (R k) :=
    (hD.preimage (Measurable.of_eval fun t => (hB _).sub (hB _))).inter (hAC k)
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
  have hdet (k : ℕ) : Measurable (sourceBrownianDeterministicShift B (s k)) :=
    Measurable.of_eval fun t => (hB _).sub (hB _)
  have hfactor (k : ℕ) : P (R k) = P (A ∩ C k) * P.map (sourceBrownianDeterministicShift B 0) D := by
    have he := congrArg (fun μ : Measure (ℝ≥0 → V) => μ D)
      (filtered_stationary_weak_restricted_shift P F B hadapt ν hind hlaw (s k) (A ∩ C k) (hACpast k))
    rw [Measure.map_apply (hdet k) hD,
      Measure.restrict_apply (hD.preimage (hdet k)), Measure.smul_apply] at he
    exact he
  simp_rw [hfactor]
  rw [ENNReal.tsum_mul_right, ← hmass]
  rfl

end ProSto.Brownian
