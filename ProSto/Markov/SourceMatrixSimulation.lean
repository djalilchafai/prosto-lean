import ProSto.Markov.SourceBernoulliBinomialTransition
import ProSto.Markov.SourceIterativePathSimulation
import ProSto.Markov.SourceMarginalForwardEquation

/-! Direct simulation of one observation and dense finite-state row updates,
as described in the Markov chapter at lines 1198–1205. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory MeasureTheory

namespace ProSto.Markov

/-- For the coin-toss gains process the horizon-n row is directly sampled
by adding the initial gain to a binomial random variable. -/
theorem direct_coin_gain_simulation (p : unitInterval) (n x : ℕ) :
    (Bin(n,p)).map (fun k => x + k) =
      transitionRowMeasure (countableKernelPower (sourceBernoulliKernel p) n) x := by
  rw [bernoulli_power_row_eq_dirac_conv_binomial, Measure.dirac_conv]

/-- One uniform input per simulated observation suffices. The same measurable
sampler accepts every starting state. At a positive-mass state it reproduces
the original chain's event-conditional law. -/
theorem direct_observation_simulation {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) :
    ∃ F : E × unitInterval → E, Measurable F ∧
      (∀ x, (volume : Measure unitInterval).map (fun u => F (x,u)) =
        iteratedTransitionKernel S n x) ∧
      ∀ x, S.initialLaw x ≠ 0 →
        (volume : Measure unitInterval).map (fun u => F (x,u)) =
          (S.measure[|{ω | S.trajectory ω 0 = x}]).map (fun ω => S.trajectory ω n) := by
  obtain ⟨_, F, _, hm, _, hrow, _⟩ := uniform_recursion_on_every_driving_space.{_,0}
    S.initialLaw S.initialLaw_sum (countableKernelPower S.transition n)
      (sourceKernelPower_row_sum _ S.transition_row_sum n)
  exact ⟨F, hm, hrow, fun x hx => (hrow x).trans (source_conditional_transition_law S n x hx).symm⟩

/-- A dense row update accumulates the value and the scalar operation count
for each output coordinate. Each visited input contributes one multiplication
and one addition to an accumulator initially zero. -/
noncomputable def denseRowUpdate {E : Type*} [Fintype E] (K : E → E → ℝ)
    (v : E → ℝ) (y : E) : ℝ × ℕ :=
  ∑ x : E, (v x * K x y, 2)

/-- The initial row is supplied. Each iteration computes the new row from the
previous one and adds the counts for all outputs to the preceding total. -/
noncomputable def denseRowIterations {E : Type*} [Fintype E] (K : E → E → ℝ)
    (v : E → ℝ) : ℕ → (E → ℝ) × ℕ
  | 0 => (v,0)
  | n + 1 =>
    let prev := denseRowIterations K v n
    let row := denseRowUpdate K prev.1
    (fun y => (row y).1, prev.2 + ∑ y, (row y).2)

/-- At every horizon the algorithm returns the singleton masses of the actual
time-n law, equivalently the initial row times Pⁿ. -/
theorem dense_row_iteration_time_law {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) :
    let ν := fun x => (S.measure.map (fun ω => S.trajectory ω 0)).real {x}
    let K := fun x y => (S.transition x y).toReal
    ∀ y, (denseRowIterations K ν n).1 y =
      (S.measure.map (fun ω => S.trajectory ω n)).real {y} ∧
      (denseRowIterations K ν n).1 y =
        ∑ x : E, ν x * (countableKernelPower S.transition n x y).toReal := by
  let law := fun k : ℕ => S.measure.map (fun ω => S.trajectory ω k)
  let ν := fun x => (law 0).real {x}
  let K := fun x y => (S.transition x y).toReal
  have h (k : ℕ) (y : E) : (denseRowIterations K ν k).1 y = (law k).real {y} := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      change (∑ x : E, ((denseRowIterations K ν k).1 x * K x y, (2 : ℕ))).1 = _
      simp only [Prod.fst_sum, ih]
      have hs := (source_marginal_convolution_hasSum S k 1 y).tsum_eq
      simpa only [tsum_fintype, countableKernelPower_one, law, K] using hs
  change ∀ y, (denseRowIterations K ν n).1 y = (law n).real {y} ∧
    (denseRowIterations K ν n).1 y = ∑ x : E, ν x * (countableKernelPower S.transition n x y).toReal
  intro y
  refine ⟨h n y,(h n y).trans ?_⟩
  have hs := (source_marginal_convolution_hasSum S 0 n y).tsum_eq
  simpa only [tsum_fintype, Nat.zero_add, law] using hs.symm

/-- The dense scalar arithmetic count for n row multiplications is exactly
2 n |E|² under the zero-initialized summation convention. -/
theorem dense_row_iteration_arithmetic_count {E : Type*} [Fintype E]
    (K : E → E → ℝ) (v : E → ℝ) (n : ℕ) :
    (denseRowIterations K v n).2 = 2 * n * Fintype.card E ^ 2 := by
  induction n with
  | zero => simp [denseRowIterations]
  | succ n ih =>
    simp only [denseRowIterations, denseRowUpdate, Prod.snd_sum, ih, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    ring

end ProSto.Markov
