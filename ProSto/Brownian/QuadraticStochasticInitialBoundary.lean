import ProSto.Brownian.QuadraticStochasticSumSourceTheorem
import ProSto.Brownian.EnglishTimeInversionInitialBoundary
import ProSto.Brownian.BmvarUniformPartitions

/-! D36 English2081–2150 omits the zero-start premise present at French2126.
The genuine W+1 source Brownian model refutes the uncorrected quadratic
formulas. The positive-time Stratonovich failure concerns convergence in
probability, not merely an unequal finite approximation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem quadraticStochastic_constant_sums (c : ℝ) (n : ℕ) :
    quadraticStochasticLeftSum (fun _ => c) n=0 ∧
    quadraticStochasticAverageSum (fun _ => c) n=0 ∧
    quadraticStochasticRightSum (fun _ => c) n=0 := by
  simp [quadraticStochasticLeftSum,quadraticStochasticAverageSum,quadraticStochasticRightSum]

theorem englishQuadratic_nonzero_initial_zero_time (n : ℕ) :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      quadraticStochasticLeftSum (fun _ => englishDeterministicNonzeroStart 0 ω 0) n=0 ∧
      quadraticStochasticAverageSum (fun _ => englishDeterministicNonzeroStart 0 ω 0) n=0 ∧
      sourceQuadraticIto englishDeterministicNonzeroStart 0 ω=(1/2:ℝ) ∧
      sourceQuadraticStratonovich englishDeterministicNonzeroStart 0 ω=(1/2:ℝ) := by
  filter_upwards [englishDeterministicNonzeroStart_initial] with ω hω
  simp [quadraticStochastic_constant_sums,sourceQuadraticIto,sourceQuadraticStratonovich,hω]

theorem englishQuadratic_nonzero_initial_not_centered :
    (∫ ω,sourceQuadraticIto englishDeterministicNonzeroStart 0 ω
      ∂brownianSourceVectorProbability 1)=(1/2:ℝ) := by
  have he : sourceQuadraticIto englishDeterministicNonzeroStart 0 =ᵐ[brownianSourceVectorProbability 1]
      (fun _ => (1/2:ℝ)) := by
    filter_upwards [englishDeterministicNonzeroStart_initial] with ω hω
    simp [sourceQuadraticIto,hω]
  rw [integral_congr_ae he,integral_const]
  simp

theorem englishQuadratic_nonzero_initial_average_error (t : ℝ≥0)
    (δ : IntervalPartition 0 (t:ℝ)) :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      brownianQuadraticPartitionAverage (fun s ω => englishDeterministicNonzeroStart s ω 0) δ ω-
        sourceQuadraticStratonovich englishDeterministicNonzeroStart t ω = -(1/2:ℝ) := by
  filter_upwards [englishDeterministicNonzeroStart_initial] with ω hω
  rw [brownianQuadraticPartitionAverage_identity]
  simp only [Real.toNNReal_zero,Real.toNNReal_coe,sourceQuadraticStratonovich,hω,Pi.one_apply]
  ring

theorem englishQuadratic_nonzero_initial_average_not_inProbability (t : ℝ≥0) (ht : 0<t) :
    ¬ TendstoInMeasure (brownianSourceVectorProbability 1)
      (brownianQuadraticPartitionAverage (fun s ω => englishDeterministicNonzeroStart s ω 0)
        (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0))
      (sourceQuadraticStratonovich englishDeterministicNonzeroStart t) := by
  intro h
  have htR : (0:ℝ)<(t:ℝ) := ht
  have hp (δ : IntervalPartition 0 (t:ℝ)) :
      (brownianSourceVectorProbability 1).real {ω | (1/4:ℝ) ≤
        ‖brownianQuadraticPartitionAverage (fun s ω => englishDeterministicNonzeroStart s ω 0) δ ω-
          sourceQuadraticStratonovich englishDeterministicNonzeroStart t ω‖}=1 := by
    have he : {ω | (1/4:ℝ) ≤
        ‖brownianQuadraticPartitionAverage (fun s ω => englishDeterministicNonzeroStart s ω 0) δ ω-
          sourceQuadraticStratonovich englishDeterministicNonzeroStart t ω‖} =ᵐ[brownianSourceVectorProbability 1]
        (univ : Set (BrownianSourceVectorSample 1)) := by
      filter_upwards [englishQuadratic_nonzero_initial_average_error t δ] with ω hω
      simp [hω]
      norm_num
    rw [measureReal_def,measure_congr he,measure_univ,ENNReal.toReal_one]
  have hlim := (tendstoInMeasure_iff_measureReal_norm.mp h) (1/4) (by norm_num)
  have hpart : Tendsto (bmvarUniformPartition 0 (t:ℝ) htR) atTop
      (comap intervalPartitionMesh (𝓝 0)) :=
    tendsto_comap_iff.mpr (bmvarUniformPartition_mesh_tendsto 0 (t:ℝ) htR)
  have hz : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hp] using hlim.comp hpart
  have he : (1:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds hz
  norm_num at he

theorem englishQuadratic_initial_source_counterexample :
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    (∀ n, ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      quadraticStochasticLeftSum (fun _ => englishDeterministicNonzeroStart 0 ω 0) n=0 ∧
      quadraticStochasticAverageSum (fun _ => englishDeterministicNonzeroStart 0 ω 0) n=0 ∧
      sourceQuadraticIto englishDeterministicNonzeroStart 0 ω=(1/2:ℝ) ∧
      sourceQuadraticStratonovich englishDeterministicNonzeroStart 0 ω=(1/2:ℝ)) ∧
    ((∫ ω,sourceQuadraticIto englishDeterministicNonzeroStart 0 ω
      ∂brownianSourceVectorProbability 1)=(1/2:ℝ)) ∧
    (∀ t : ℝ≥0, 0<t → ¬ TendstoInMeasure (brownianSourceVectorProbability 1)
      (brownianQuadraticPartitionAverage (fun s ω => englishDeterministicNonzeroStart s ω 0)
        (u := 0) (v := (t:ℝ)))
      (comap intervalPartitionMesh (𝓝 0))
      (sourceQuadraticStratonovich englishDeterministicNonzeroStart t)) :=
  ⟨englishDeterministicNonzeroStart_isFrench,englishDeterministicNonzeroStart_isEnglish,
    englishQuadratic_nonzero_initial_zero_time,englishQuadratic_nonzero_initial_not_centered,
    englishQuadratic_nonzero_initial_average_not_inProbability⟩

end ProSto.Brownian
