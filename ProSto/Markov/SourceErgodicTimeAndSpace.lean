import ProSto.Markov.SourceErgodicSignedAverages
import ProSto.Markov.SourceErgodicVisitFrequency
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Equal discrete and continuous-time averages for the step interpolation,
and the reciprocal return-frequency identity on the original chain. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem ergodic_step_interpolation_sum (a : ℕ → ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..(n:ℝ), a ⌊t⌋₊) = ∑ k ∈ Finset.range n,a k := by
  have eq (k : ℕ) : EqOn (fun t : ℝ => a ⌊t⌋₊) (fun _ => a k) (Ico (k:ℝ) (k+1)) :=
    fun t ht => congrArg a (Nat.floor_eq_on_Ico k t ht)
  have int (k : ℕ) : IntervalIntegrable (fun t : ℝ => a ⌊t⌋₊) volume k (k+1) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).mpr
      ((integrableOn_congr_fun (eq k) measurableSet_Ico).mpr (integrableOn_const (by simp)))
  have step (k : ℕ) : (∫ t in (k:ℝ)..(k+1), a ⌊t⌋₊) = a k := by
    rw [intervalIntegral.integral_of_le (by linarith),←integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (eq k)]
    simp [Real.volume_Ico,measureReal_def]
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun k : ℕ => (k:ℝ)) (n:=n)
    (f:=fun t : ℝ => a ⌊t⌋₊) (fun k _ => by simpa using int k)
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,step] using h.symm

theorem ergodic_time_space_identity (S : SourceMarkovProcess Ω E)
    (hi : ∀ a b, sourceKernelLeads S.transition a b)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : InvariantENNWeight S.transition (fun z => μ {z}))
    (f : E → ℝ) (hf : Integrable f μ) :
    (∀ ω n, pathRewardSum f n (S.trajectory ω)/(n:ℝ) =
      (∫ t in (0:ℝ)..(n:ℝ), f (S.trajectory ω ⌊t⌋₊))/(n:ℝ)) ∧
    (∑' z, f z * (μ {z}).toReal) = ∫ z, f z ∂μ ∧
    (∀ᵐ ω ∂S.measure, Tendsto (fun n : ℕ =>
      (∫ t in (0:ℝ)..(n:ℝ), f (S.trajectory ω ⌊t⌋₊))/(n:ℝ)) atTop (𝓝 (∫ z,f z ∂μ))) ∧
    ∀ x, μ {x} * canonicalMeanReturnTime S.transition S.transition_row_sum x = 1 ∧
      μ {x} = (canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹ ∧
      ∀ᵐ ω ∂S.measure, Tendsto (fun n => (singletonVisitCount x (S.trajectory ω) n:ℝ)/n) atTop
        (𝓝 (μ {x}).toReal) := by
  have hpos := irreducible_invariantProbability_positiveRecurrent S.transition S.transition_row_sum
    (fun z => μ {z}) hμ (probabilityMeasure_atom_sum _ inferInstance) hi
  have recs (x : E) := (sourceStateRecurrent_iff_actual_return _ _ x).mpr (hpos.1 x)
  have eq (ω : Ω) (n : ℕ) := ergodic_step_interpolation_sum (fun k => f (S.trajectory ω k)) n
  refine ⟨fun ω n => by rw [eq]; rfl,(source_integral_eq_weighted_tsum μ f hf).symm,?_,?_⟩
  · have lim := (sourceMarkov_probability_invariant_time_strongLaw S hi recs μ inferInstance hμ f hf).1
    simpa only [eq,pathRewardSum] using lim
  · intro x
    have h := hpos.2 x
    have h0 : canonicalMeanReturnTime S.transition S.transition_row_sum x ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_canonicalMeanReturnTime _ _ x)).ne'
    refine ⟨by rw [h.2,ENNReal.inv_mul_cancel h0 h.1.ne],h.2,?_⟩
    rw [h.2]
    exact (ergodic_visit_frequency_and_recurrence S hi x).2.1

end ProSto.Markov
