import ProSto.Markov.SourceConditionalIteratedTransition
import ProSto.Markov.BernoulliIidGainsSource
import ProSto.Poisson.BernoulliPoissonSourceBinomialSum
import Mathlib.MeasureTheory.Group.Convolution

/-! The iterated Bernoulli transition law in `ch-markov.tex`, lines 335–336. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal MeasureTheory

namespace ProSto.Markov

private theorem bernoulli_power_step (p : unitInterval) (n x y : ℕ) :
    countableKernelPower (sourceBernoulliKernel p) (n+1) x y =
      ENNReal.ofReal (1-(p : ℝ)) * countableKernelPower (sourceBernoulliKernel p) n x y +
      ENNReal.ofReal p * countableKernelPower (sourceBernoulliKernel p) n (x+1) y := by
  rw [sourceKernelPower_left_recurrence]
  simp [sourceBernoulliKernel, add_mul, ite_mul, ENNReal.tsum_add]

private theorem bernoulli_power_translate (p : unitInterval) (n x a b : ℕ) :
    countableKernelPower (sourceBernoulliKernel p) n (x+a) (x+b) =
      countableKernelPower (sourceBernoulliKernel p) n a b := by
  induction n generalizing a b with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    rw [bernoulli_power_step, bernoulli_power_step, Nat.add_assoc, ih, ih]

private theorem bernoulli_power_below (p : unitInterval) (n x y : ℕ) (h : y < x) :
    countableKernelPower (sourceBernoulliKernel p) n x y = 0 := by
  induction n generalizing x with
  | zero => simp [countableKernelPower, Nat.ne_of_gt h]
  | succ n ih => simp [bernoulli_power_step, ih _ h, ih _ (Nat.lt_succ_of_lt h)]

/-- The actual independent Bernoulli gains have the binomial law at each
horizon. This also evaluates the zero-start row of the transition powers. -/
theorem bernoulli_gains_binomial_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℕ) (p : unitInterval)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε μ)
    (hlaw : ∀ i, HasLaw (ε i) (Ber(1,0,p)) μ) (n : ℕ) :
    HasLaw (sourceBernoulliGains ε n) (Bin(n,p)) μ := by
  have he : (fun ω => ∑ i : Fin n, ε i.val ω) = sourceBernoulliGains ε n :=
    funext fun ω => Fin.sum_univ_eq_sum_range (fun j => ε j ω) n
  simpa only [he, Fintype.card_fin] using
    ProSto.Poisson.sourceIidBernoulli_sum_hasLaw μ (fun i : Fin n => ε i.val)
      (fun i => hm _) p (fun i => hlaw _) (hind.precomp Fin.val_injective)

private theorem bernoulli_zero_row (p : unitInterval) (n y : ℕ) :
    countableKernelPower (sourceBernoulliKernel p) n 0 y = Bin(n,p) {y} := by
  let μ := Measure.infinitePi (fun _ : ℕ => Ber((1:ℕ),0,p))
  let ε := fun (i : ℕ) (ω : ℕ → ℕ) => ω i
  obtain ⟨hi, hm, hl⟩ := sourceBernoulliGains_iid_model p
  let S := sourceBernoulliGainsProcess μ ε p hm hi hl
  have h := sourceMarkovProcess_marginal S n y
  change μ {ω | sourceBernoulliGains ε n ω = y} =
    ∑' z : ℕ, (if z = 0 then 1 else 0) * countableKernelPower (sourceBernoulliKernel p) n z y at h
  simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq] at h
  rw [← h, ← (bernoulli_gains_binomial_law μ ε p hm hi hl n).map_eq,
    Measure.map_apply (show Measurable (sourceBernoulliGains ε n) by unfold sourceBernoulliGains; fun_prop)
      (measurableSet_singleton y)]
  rfl

/-- Every row of the iterated kernel is the convolution of the point mass at
the starting gain with the binomial distribution. -/
theorem bernoulli_power_row_eq_dirac_conv_binomial (p : unitInterval) (n x : ℕ) :
    transitionRowMeasure (countableKernelPower (sourceBernoulliKernel p) n) x =
      Measure.dirac x ∗ Bin(n,p) := by
  rw [Measure.dirac_conv]
  apply Measure.ext_of_singleton
  intro y
  rw [source_transitionRowMeasure_singleton, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  by_cases h : x ≤ y
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
    have eqs : (fun z : ℕ => x + z) ⁻¹' {x+b} = {b} := by ext z; simp
    rw [eqs, ← bernoulli_zero_row p n b]
    simpa only [Nat.add_zero] using bernoulli_power_translate p n x 0 b
  · have eqs : (fun z : ℕ => x + z) ⁻¹' {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      change x+z = y at hz
      omega
    rw [eqs, measure_empty, bernoulli_power_below p n x y (by omega)]

/-- On each occupied starting state of the given Bernoulli chain, its actual
conditional law agrees with that row and its shifted binomial distribution. -/
theorem bernoulli_conditional_law_eq_dirac_conv_binomial {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω ℕ) (p : unitInterval) (hK : S.transition = sourceBernoulliKernel p)
    (n x : ℕ) (hx : S.initialLaw x ≠ 0) :
    (S.measure[|{ω | S.trajectory ω 0 = x}]).map (fun ω => S.trajectory ω n) =
      iteratedTransitionKernel S n x ∧
    iteratedTransitionKernel S n x = Measure.dirac x ∗ Bin(n,p) := by
  constructor
  · exact source_conditional_transition_law S n x hx
  · change transitionRowMeasure (countableKernelPower S.transition n) x = _
    rw [hK, bernoulli_power_row_eq_dirac_conv_binomial]

end ProSto.Markov
