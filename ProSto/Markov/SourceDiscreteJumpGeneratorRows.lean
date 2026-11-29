import ProSto.Markov.SourceDiscreteJumpMarginals
import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Poisson.CtmcActualGeneratorRow

/-! Generator description of the discrete holding and next-state laws, lines 1154–1169. -/

open MeasureTheory ProbabilityTheory ProSto.Poisson Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

variable {E Ω : Type*} [DecidableEq E]

/-- The signed countable row of P−I is summable and its sum vanishes. -/
theorem discrete_jump_generator_entries (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    greenGeneratorEntry K x x = (K x x).toReal - 1 ∧
    (∀ y, x ≠ y → greenGeneratorEntry K x y = (K x y).toReal) ∧
    HasSum (greenGeneratorEntry K x) 0 := by
  refine ⟨by simp [greenGeneratorEntry], fun y hy => by simp [greenGeneratorEntry, hy], ?_⟩
  have hfin : ∑' y, K x y ≠ ⊤ := (hK x) ▸ ENNReal.one_ne_top
  have hr := (ENNReal.summable_toReal hfin).hasSum
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin), hK, ENNReal.toReal_one] at hr
  have hs := hr.sub (hasSum_ite_eq' x (1 : ℝ))
  rw [sub_self] at hs
  apply hs.congr_fun
  intro y
  by_cases h : x = y <;> simp [greenGeneratorEntry, h]

/-- The normalized countable sum of off-diagonal point masses written with the generator. -/
def discreteGeneratorDestinationLaw [MeasurableSpace E] (K : E → E → ℝ≥0∞) (x : E) : Measure E :=
  Measure.sum fun y => (if y = x then 0 else
    ENNReal.ofReal (greenGeneratorEntry K x y / (-greenGeneratorEntry K x x))) • Measure.dirac y

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem generator_eq_rate_one (K : E → E → ℝ≥0∞) (x y : E) :
    greenGeneratorEntry K x y = sourceCtmcGenerator (fun _ => 1) K x y := by
  simp [greenGeneratorEntry,sourceCtmcGenerator,eq_comm]

private theorem destination_eq_generator (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (x : E)
    (hx : K x x < 1) : sourceCtmcDiscreteExitMeasure K x = discreteGeneratorDestinationLaw K x := by
  unfold sourceCtmcDiscreteExitMeasure discreteGeneratorDestinationLaw
  congr 1
  funext y
  by_cases hy : y = x
  · simp [hy,sourceCtmcDiscreteExitRow]
  · have he := sourceCtmcGenerator_exit_destination (fun _ => 1) (fun _ => zero_lt_one) K hK x hx y hy
    rw [sourceCtmcDiscreteExitMeasure_singleton] at he
    simp only [ite_eq_right hy, generator_eq_rate_one, div_neg]
    rw [he, neg_div]

/-- The actual holding and destination are independent draws from the two printed laws,
with the geometric parameter explicitly equal to minus the diagonal entry of P−I. -/
theorem discrete_jump_generator_pair_law [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (n : ℕ) (x : E) (hp : S.measure (discreteJumpEndpoint S n x) ≠ 0) (hx : S.transition x x < 1) :
    let μ := S.measure[|discreteJumpEndpoint S n x]
    ∃ p : unitInterval, (p : ℝ) = -greenGeneratorEntry S.transition x x ∧ 0 < (p : ℝ) ∧
      HasLaw (fun ω => (discreteJumpHolding S n ω, discreteJumpDestination S n ω))
        (((geometricMeasure p).map Nat.succ).prod (discreteGeneratorDestinationLaw S.transition x)) μ := by
  have ⟨_,hi,hd,hy⟩ := discrete_jump_nonabsorbing_laws S n x hp hx
  let p := sourceCtmcExitSuccess S.transition S.transition_row_sum x
  refine ⟨p, ?_, ?_, ?_⟩
  · change 1 - (S.transition x x).toReal = _
    simp [greenGeneratorEntry]
  · have hp0 := sourceCtmcExitSuccess_ne_zero S.transition S.transition_row_sum x hx
    exact_mod_cast (pos_iff_ne_zero.mpr hp0)
  · rw [← destination_eq_generator S.transition S.transition_row_sum x hx]
    let := S.probability
    let := cond_isProbabilityMeasure hp
    exact (indepFun_iff_hasLaw_prodMk_prod hd hy).mp hi

end ProSto.Markov
