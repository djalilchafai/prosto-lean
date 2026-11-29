import ProSto.Conditioning.GaltonWatsonGenerationIntegrability
import ProSto.Conditioning.GaltonWatsonHistoryIndependence
import ProSto.Conditioning.SourceConditionalIndependentMean

/-! Event tests for a fixed current-row prefix against every event in the
population-history sigma algebra. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_prefix_sum_history_event_test
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (n z : ℕ) (A : Set GaltonWatsonOffspringArray)
    (hA : MeasurableSet[galtonWatsonHistorySigma n] A) :
    (∫ ω in A, (galtonWatsonRowPrefixSum z n ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) =
      (galtonWatsonOffspringArrayLaw μ).real A *
        ((z : ℝ) * ∫ k, (k : ℝ) ∂μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let B : MeasurableSpace GaltonWatsonOffspringArray := galtonWatsonHistorySigma n
  let row : GaltonWatsonOffspringArray → ℕ → ℕ := fun ω => ω n
  let S : (ℕ → ℕ) → ℝ := fun r => ∑ k ∈ Finset.range z, (r k : ℝ)
  let X : GaltonWatsonOffspringArray → ℝ := fun ω => S (row ω)
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have houter : Measurable (fun ω : GaltonWatsonOffspringArray => ω n) :=
    measurable_pi_apply n
  have hrow : Measurable row := by
    apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply k).comp houter
  have hS : Measurable S := by
    change Measurable (fun r : ℕ → ℕ => ∑ k ∈ Finset.range z, (r k : ℝ))
    fun_prop
  have hXmeas : Measurable X := hS.comp hrow
  have hXeq : X = fun ω => (galtonWatsonRowPrefixSum z n ω : ℝ) := by
    funext ω
    simp [X, S, row, galtonWatsonRowPrefixSum]
  have hXint : Integrable X P := by
    rw [hXeq]
    exact galtonWatson_fixed_prefix_integrable μ hμ n z
  have hrowIndep := galtonWatson_currentRow_independent_of_history μ n
  have hXle : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap row inferInstance := by
    apply measurable_iff_comap_le.mp
    exact hS.comp (measurable_iff_comap_le.mpr le_rfl)
  have hXindep : Indep (MeasurableSpace.comap X inferInstance) B P :=
    indep_of_indep_of_le hrowIndep hXle le_rfl
  have hBambient : B ≤ (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) := by
    unfold B galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le
  have htest := sourceIndependent_mean_event_tests
    (mΩ := MeasurableSpace.pi) P B hBambient X hXint hXindep A hA
  have hmean : ∫ ω, X ω ∂P =
      (z : ℝ) * ∫ k, (k : ℝ) ∂μ := by
    rw [hXeq]
    exact galtonWatson_fixed_prefix_mean μ hμ n z
  have htest' : (∫ ω in A,
      (galtonWatsonRowPrefixSum z n ω : ℝ) ∂P) =
      P.real A * ((z : ℝ) * ∫ k, (k : ℝ) ∂μ) := by
    rw [hmean] at htest
    simpa [hXeq] using htest
  simpa [P] using htest'

theorem galtonWatson_next_population_history_event_test
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ)
    (A : Set GaltonWatsonOffspringArray)
    (hA : MeasurableSet[galtonWatsonHistorySigma n] A) :
    (∫ ω in A, (galtonWatsonPopulation (n + 1) ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) =
      (∫ ω in A, (∫ k : ℕ, (k : ℝ) ∂μ) *
        (galtonWatsonPopulation n ω : ℝ) ∂galtonWatsonOffspringArrayLaw μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let C : ℕ → Set GaltonWatsonOffspringArray :=
    fun z => A ∩ {ω | galtonWatsonPopulation n ω = z}
  let m : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  let next : GaltonWatsonOffspringArray → ℝ :=
    fun ω => (galtonWatsonPopulation (n + 1) ω : ℝ)
  let candidate : GaltonWatsonOffspringArray → ℝ :=
    fun ω => m * (galtonWatsonPopulation n ω : ℝ)
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have hpopB : Measurable[galtonWatsonHistorySigma n] (galtonWatsonPopulation n) := by
    apply measurable_iff_comap_le.mpr
    unfold galtonWatsonHistorySigma
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hC_B : ∀ z, MeasurableSet[galtonWatsonHistorySigma n] (C z) := by
    intro z
    exact hA.inter (hpopB (measurableSet_singleton z))
  have hBambient : galtonWatsonHistorySigma n ≤
      (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) := by
    unfold galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le
  have hC : ∀ z, MeasurableSet (C z) := by
    intro z
    exact hBambient (C z) (hC_B z)
  have hdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    have hzi : galtonWatsonPopulation n ω = i := hi.2
    have hzj : galtonWatsonPopulation n ω = j := hj.2
    exact hij (hzi.symm.trans hzj)
  have hcover : (⋃ z, C z) = A := by
    ext ω
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨z, hz⟩
      exact hz.1
    · intro hω
      exact Set.mem_iUnion.mpr ⟨galtonWatsonPopulation n ω,
        Set.mem_inter hω rfl⟩
  have hnextInt := galtonWatson_population_integrable μ hμ (n + 1)
  have hZnInt := galtonWatson_population_integrable μ hμ n
  have hCandInt : Integrable candidate P := by
    exact hZnInt.const_mul m
  have hCellNext : ∀ z,
      (∫ ω in C z, next ω ∂P) = P.real (C z) * ((z : ℝ) * m) := by
    intro z
    have hEq : Set.EqOn next
        (fun ω => (galtonWatsonRowPrefixSum z n ω : ℝ)) (C z) := by
      intro ω hω
      have hz : galtonWatsonPopulation n ω = z := hω.2
      simp [next, galtonWatsonPopulation, galtonWatsonRowPrefixSum, hz]
    calc
      ∫ ω in C z, next ω ∂P =
          ∫ ω in C z, (galtonWatsonRowPrefixSum z n ω : ℝ) ∂P :=
            setIntegral_congr_fun (hC z) hEq
      _ = P.real (C z) * ((z : ℝ) * m) := by
            simpa [m] using
              galtonWatson_prefix_sum_history_event_test μ hμ n z (C z) (hC_B z)
  have hCellCand : ∀ z,
      (∫ ω in C z, candidate ω ∂P) = P.real (C z) * ((z : ℝ) * m) := by
    intro z
    calc
      ∫ ω in C z, candidate ω ∂P = ∫ ω in C z, m * (z : ℝ) ∂P := by
        apply setIntegral_congr_fun (hC z)
        intro ω hω
        have hz : galtonWatsonPopulation n ω = z := hω.2
        simp [candidate, hz]
      _ = P.real (C z) * ((z : ℝ) * m) := by
        rw [setIntegral_const]
        simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hnextHasSum := hasSum_integral_iUnion hC hdisj
    (hnextInt.integrableOn.mono_set (Set.subset_univ _))
  have hnextHasSum' : HasSum (fun z => ∫ ω in C z, next ω ∂P)
      (∫ ω in A, next ω ∂P) := by simpa [hcover] using hnextHasSum
  have hCandHasSum := hasSum_integral_iUnion hC hdisj
    (hCandInt.integrableOn.mono_set (Set.subset_univ _))
  have hCandHasSum' : HasSum (fun z => ∫ ω in C z, candidate ω ∂P)
      (∫ ω in A, candidate ω ∂P) := by simpa [hcover] using hCandHasSum
  calc
    ∫ ω in A, next ω ∂P = ∑' z, ∫ ω in C z, next ω ∂P :=
      hnextHasSum'.tsum_eq.symm
    _ = ∑' z, ∫ ω in C z, candidate ω ∂P :=
      tsum_congr (fun z => (hCellNext z).trans (hCellCand z).symm)
    _ = ∫ ω in A, candidate ω ∂P := hCandHasSum'.tsum_eq

theorem galtonWatson_next_population_condExp_history_ae
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ) :
    (galtonWatsonOffspringArrayLaw μ)[
      (fun ω => (galtonWatsonPopulation (n + 1) ω : ℝ)) |
      galtonWatsonHistorySigma n] =ᵐ[galtonWatsonOffspringArrayLaw μ]
      fun ω => (∫ k : ℕ, (k : ℝ) ∂μ) *
        (galtonWatsonPopulation n ω : ℝ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let B : MeasurableSpace GaltonWatsonOffspringArray := galtonWatsonHistorySigma n
  let f : GaltonWatsonOffspringArray → ℝ :=
    fun ω => (galtonWatsonPopulation (n + 1) ω : ℝ)
  let g : GaltonWatsonOffspringArray → ℝ :=
    fun ω => (∫ k : ℕ, (k : ℝ) ∂μ) * (galtonWatsonPopulation n ω : ℝ)
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have hle : B ≤ (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) := by
    unfold B galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le
  have hf : Integrable f P := by
    exact galtonWatson_population_integrable μ hμ (n + 1)
  have hg : Integrable g P := by
    exact (galtonWatson_population_integrable μ hμ n).const_mul _
  have hgm : AEStronglyMeasurable g P := hg.aestronglyMeasurable
  have htest : ∀ s, MeasurableSet[galtonWatsonHistorySigma n] s → P s < ⊤ →
      ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := by
    intro s hs _
    have h := galtonWatson_next_population_history_event_test μ hμ n s hs
    simpa [P, f, g] using h.symm
  have hrestricted : ∀ s, MeasurableSet[galtonWatsonHistorySigma n] s →
      P s < ⊤ → IntegrableOn g s P := by
    intro s _ _
    exact hg.integrableOn.mono_set (Set.subset_univ _)
  have hZnB : Measurable[galtonWatsonHistorySigma n] (galtonWatsonPopulation n) := by
    apply measurable_iff_comap_le.mpr
    unfold galtonWatsonHistorySigma
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hgmB : Measurable[galtonWatsonHistorySigma n] g := by
    dsimp [g]
    exact measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hZnB)
  have hgmB' : AEStronglyMeasurable[galtonWatsonHistorySigma n] g P :=
    hgmB.aestronglyMeasurable
  have hce := ae_eq_condExp_of_forall_setIntegral_eq hle hf hrestricted htest hgmB'
  simpa [P, f, g] using hce.symm

end ProSto.Conditioning
