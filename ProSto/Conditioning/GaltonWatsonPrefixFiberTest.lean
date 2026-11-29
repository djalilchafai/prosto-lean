import ProSto.Conditioning.GaltonWatsonFixedPrefixMean
import ProSto.Conditioning.GaltonWatsonHistoryIndependence
import ProSto.Conditioning.SourceConditionalIndependentMean

/-! For each fixed population-size fiber, the next-generation prefix sum has
the expected integral factorization. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_prefix_sum_fiber_test
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n z : ℕ) :
    (∫ ω in {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z},
      (galtonWatsonRowPrefixSum z n ω : ℝ) ∂galtonWatsonOffspringArrayLaw μ) =
      (galtonWatsonOffspringArrayLaw μ).real
        {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z} *
        ((z : ℝ) * ∫ k, (k : ℝ) ∂μ) := by
  let P : Measure GaltonWatsonOffspringArray := galtonWatsonOffspringArrayLaw μ
  let B : MeasurableSpace GaltonWatsonOffspringArray := galtonWatsonHistorySigma n
  let row : GaltonWatsonOffspringArray → ℕ → ℕ := fun ω => ω n
  let S : (ℕ → ℕ) → ℝ := fun r => ∑ k ∈ Finset.range z, (r k : ℝ)
  let X : GaltonWatsonOffspringArray → ℝ := fun ω => S (row ω)
  let A : Set GaltonWatsonOffspringArray := {ω | galtonWatsonPopulation n ω = z}
  letI : MeasurableSpace GaltonWatsonOffspringArray := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := galtonWatson_arrayLaw_probability μ
  have houter : Measurable (fun ω : GaltonWatsonOffspringArray => ω n) :=
    measurable_pi_apply n
  have hrowmeas : Measurable row := by
    apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply k).comp houter
  have hSmeas : Measurable S := by
    change Measurable (fun r : ℕ → ℕ => ∑ k ∈ Finset.range z, (r k : ℝ))
    fun_prop
  have hXmeas : Measurable X := hSmeas.comp hrowmeas
  have hPrefixEq : X = fun ω => (galtonWatsonRowPrefixSum z n ω : ℝ) := by
    funext ω
    simp [X, S, row, galtonWatsonRowPrefixSum]
  have hXint : Integrable X P := by
    rw [hPrefixEq]
    exact galtonWatson_fixed_prefix_integrable μ hμ n z
  have hrowIndep := galtonWatson_currentRow_independent_of_history μ n
  have hSsigma : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap row inferInstance := by
    apply measurable_iff_comap_le.mp
    exact hSmeas.comp (measurable_iff_comap_le.mpr le_rfl)
  have hXindep : Indep (MeasurableSpace.comap X inferInstance) B P := by
    exact indep_of_indep_of_le hrowIndep hSsigma le_rfl
  have hpopB : Measurable[B] (galtonWatsonPopulation n) := by
    apply measurable_iff_comap_le.mpr
    unfold B galtonWatsonHistorySigma
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hA : MeasurableSet[B] A := hpopB (measurableSet_singleton z)
  have hB : B ≤ (MeasurableSpace.pi : MeasurableSpace GaltonWatsonOffspringArray) := by
    unfold B galtonWatsonHistorySigma
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (galtonWatsonPopulation_measurable j).comap_le
  have htest := sourceIndependent_mean_event_tests
    (mΩ := MeasurableSpace.pi) P B hB X hXint hXindep A hA
  have hmean : ∫ ω, X ω ∂P = (z : ℝ) * ∫ k, (k : ℝ) ∂μ := by
    rw [hPrefixEq]
    exact galtonWatson_fixed_prefix_mean μ hμ n z
  have hmean' : (∫ ω, (galtonWatsonRowPrefixSum z n ω : ℝ) ∂P) =
      (z : ℝ) * ∫ k, (k : ℝ) ∂μ := by
    rw [← hPrefixEq]
    exact hmean
  rw [hmean] at htest
  have htest' : (∫ ω in A,
      (galtonWatsonRowPrefixSum z n ω : ℝ) ∂P) =
      P.real A * ((z : ℝ) * ∫ k, (k : ℝ) ∂μ) := by
    simpa [hPrefixEq] using htest
  simpa [A, P] using htest'

end ProSto.Conditioning
