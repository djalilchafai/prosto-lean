import ProSto.Markov.ReversibilityFunctionalFullSourceTheorem
import ProSto.Markov.SourceReversibleFiniteWordCriterion
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The row Jensen inequality and every stage of the source's
nonnegative double-sum calculation. -/
theorem reversible_jensen_tonelli_calculation (μ : Measure E) (K : E → E → ℝ≥0∞)
    (rows : ∀ x,∑' y,K x y=1) (rev : SourceReversibleMeasure K μ) (f : E → ℂ) (mem : MemLp f 2 μ) :
    let u := fun y => ENNReal.ofReal (‖f y‖^2)
    let v := fun x => ENNReal.ofReal (‖sourceComplexKernelAverage K f x‖^2)
    (∀ᵐ x ∂μ, v x ≤ ∑' y, K x y*u y) ∧
    (∑' x,v x*μ {x}) ≤ ∑' x,∑' y,K x y*u y*μ {x} ∧
    (∑' x,∑' y,K x y*u y*μ {x}) = ∑' x,∑' y,K y x*u y*μ {y} ∧
    (∑' x,∑' y,K y x*u y*μ {y}) = ∑' y,(u y*μ {y})*(∑' x,K y x) ∧
    (∑' y,(u y*μ {y})*(∑' x,K y x)) = ∑' y,u y*μ {y} ∧
    (∑' y,u y*μ {y}) < ⊤ ∧ MemLp (sourceComplexKernelAverage K f) 2 μ := by
  intro u v
  have inv := sourceDetailedBalance_measure_invariant μ K rows rev.2.2
  have jensen : ∀ᵐ x ∂μ, v x ≤ ∑' y,K x y*u y := by
    filter_upwards [sourceInvariant_memLp_rows_ae μ K inv f mem] with x fx
    have := sourceKernelRowMeasure_probability K rows x
    have bound := ENNReal.ofReal_le_ofReal (sourceComplexAverage_jensen _ f fx)
    rw [ofReal_integral_eq_lintegral_ofReal (fx.integrable_norm_pow (by norm_num))
      (ae_of_all _ (fun y => sq_nonneg ‖f y‖)),sourceKernelRowMeasure_lintegral] at bound
    exact bound.trans_eq (tsum_congr fun y => mul_comm _ _)
  refine ⟨jensen,?_,?_,?_,?_,?_,(sourceComplexKernelAverage_memLp μ K rows inv f mem).1⟩
  · have h := lintegral_mono_ae jensen
    rw [lintegral_countable',lintegral_countable'] at h
    simpa only [ENNReal.tsum_mul_right] using h
  · apply tsum_congr; intro x; apply tsum_congr; intro y
    calc K x y*u y*μ {x} = (μ {x}*K x y)*u y := by ac_rfl
         _ = _ := by rw [rev.2.2 x y]; ac_rfl
  · rw [ENNReal.tsum_comm]
    apply tsum_congr; intro y
    rw [←ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by ac_rfl
  · simp only [rows,mul_one]
  · have h := (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun y => sq_nonneg ‖f y‖))).mp
      (mem.integrable_norm_pow (by norm_num)).hasFiniteIntegral
    rwa [lintegral_countable'] at h
end ProSto.Markov
