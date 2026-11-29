import ProSto.Markov.SourceKernelLawMeasures
import ProSto.Markov.CountableKernelLawAction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Matrix multiplication for expectations on the original Markov chain,
`ch-markov.tex` lines 340–352. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Pairing the row of atom masses with an integrable real column gives a
convergent sum equal to its integral on the discrete state space. -/
theorem countable_law_mean_hasSum (ν : Measure E) (f : E → ℝ) (hf : Integrable f ν) :
    HasSum (fun x => ν.real {x} * f x) (∫ x, f x ∂ν) := by
  have hi : Integrable f (Measure.sum fun x => ν {x} • Measure.dirac x) := by
    rwa [Measure.sum_smul_dirac]
  simpa only [integral_smul_measure, integral_dirac, smul_eq_mul, Measure.sum_smul_dirac,
    Measure.real_def] using hasSum_integral_measure hi

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem observation_hasSum (μ : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (f : E → ℝ) (hf : Integrable (fun ω => f (X ω)) μ) :
    HasSum (fun y => μ.real {ω | X ω = y} * f y) (∫ ω, f (X ω) ∂μ) := by
  have hm : Measurable f := measurable_of_countable f
  have hi : Integrable f (μ.map X) := (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mpr hf
  have h := countable_law_mean_hasSum (μ.map X) f hi
  have pre (y : E) : X ⁻¹' {y} = {ω | X ω = y} := by ext ω; simp
  simpa only [Measure.real_def, Measure.map_apply hX (measurableSet_singleton _), pre,
    integral_map hX.aemeasurable hm.aestronglyMeasurable] using h

/-- Both sums in the printed calculation converge to the original
expectation. The second sum is over all initial and final state pairs. -/
theorem source_expectation_marginal_and_joint_hasSum [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (f : E → ℝ)
    (hf : Integrable (fun ω => f (S.trajectory ω n)) S.measure) :
    let M := ∫ ω, f (S.trajectory ω n) ∂S.measure
    HasSum (fun y => S.measure.real {ω | S.trajectory ω n = y} * f y) M ∧
    HasSum (fun a : E × E => (S.initialLaw a.1).toReal *
      (countableKernelPower S.transition n a.1 a.2).toReal * f a.2) M := by
  let J (ω : Ω) := (S.trajectory ω 0, S.trajectory ω n)
  have hm : Measurable J := (sourceMarkovProcess_coordinate_measurable S 0).prodMk
    (sourceMarkovProcess_coordinate_measurable S n)
  have hj (a : E × E) : S.measure.real {ω | J ω = a} =
      (S.initialLaw a.1).toReal * (countableKernelPower S.transition n a.1 a.2).toReal := by
    have he : {ω | J ω = a} = {ω | S.trajectory ω 0 = a.1 ∧ S.trajectory ω n = a.2} := by
      ext ω
      exact Prod.ext_iff
    rw [Measure.real_def, he, sourceMarkovProcess_initial_final_joint, ENNReal.toReal_mul]
  refine ⟨observation_hasSum S.measure _ (sourceMarkovProcess_coordinate_measurable S n) f hf, ?_⟩
  simpa only [hj] using observation_hasSum S.measure J hm (fun a => f a.2) hf

/-- The law at time n is the original initial law multiplied by the nth
transition matrix. Its integral is the row-matrix-column product νPⁿf. -/
theorem source_law_and_matrix_expectation [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (f : E → ℝ)
    (hf : Integrable (fun ω => f (S.trajectory ω n)) S.measure) :
    S.measure.map (fun ω => S.trajectory ω n) =
      sourceKernelLawMeasure S.transition (S.measure.map (fun ω => S.trajectory ω 0)) n ∧
    (∫ ω, f (S.trajectory ω n) ∂S.measure) =
      ProSto.Appendices.countablePairing (fun x => (S.initialLaw x).toReal)
        (sourceCountableKernelAverage (fun x y => (countableKernelPower S.transition n x y).toReal) f) := by
  refine ⟨sourceMarkov_timeLaw_eq_initialAction S n, ?_⟩
  have h := (source_expectation_marginal_and_joint_hasSum S n f hf).2
  rw [← h.tsum_eq, h.summable.tsum_prod]
  unfold ProSto.Appendices.countablePairing sourceCountableKernelAverage
  apply tsum_congr
  intro x
  simp only [mul_assoc, tsum_mul_left]

end ProSto.Markov
