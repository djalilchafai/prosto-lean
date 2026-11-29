import ProSto.Markov.KernelLawMeasureCompositionContraction

/-! The discrete forward equation for the actual one-time laws of the chain,
`ch-markov.tex` lines 383–391. The signed generator is calculated over ℝ. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
private theorem hasSum_sub_identity_column (u k : E → ℝ) (y : E) (a : ℝ)
    (h : HasSum (fun x => u x * k x) a) :
    HasSum (fun x => u x * (k x - (if x = y then 1 else 0 : ℝ))) (a - u y) := by
  have hi : HasSum (fun x => u x * (if x = y then 1 else 0 : ℝ)) (u y) := by
    have he (x : E) : u x * (if x = y then 1 else 0 : ℝ) = if x = y then u y else 0 := by
      by_cases hx : x = y <;> simp [hx]
    simpa only [he] using (hasSum_ite_eq y (u y) : HasSum _ _)
  simpa only [mul_sub] using h.sub hi

/-- For each terminal state the sum over intermediate states converges to
the original marginal. Both times may be zero. -/
theorem source_marginal_convolution_hasSum (S : SourceMarkovProcess Ω E) (n m : ℕ) (y : E) :
    let law := fun k : ℕ => S.measure.map (fun ω => S.trajectory ω k)
    HasSum (fun x => (law n).real {x} * (countableKernelPower S.transition m x y).toReal)
      ((law (n + m)).real {y}) := by
  let law := fun k : ℕ => S.measure.map (fun ω => S.trajectory ω k)
  change HasSum _ ((law (n + m)).real {y})
  have htime (k : ℕ) : law k = sourceKernelLawMeasure S.transition (law 0) k :=
    sourceMarkov_timeLaw_eq_initialAction S k
  have hstep : law (n + m) = sourceKernelLawMeasure S.transition (law n) m := by
    rw [htime n, sourceKernelLawMeasure_compose, ← htime]
  have hsum : (∑' x, law n {x} * countableKernelPower S.transition m x y) = law (n + m) {y} := by
    rw [hstep, sourceKernelLawMeasure_singleton]
  let := S.probability
  have hfinite : (∑' x, law n {x} * countableKernelPower S.transition m x y) ≠ ⊤ := by
    rw [hsum]
    exact measure_ne_top _ _
  have hreal := (ENNReal.summable_toReal hfinite).hasSum
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfinite), hsum] at hreal
  simpa only [ENNReal.toReal_mul, Measure.real_def, law] using hreal

/-- The forward difference of the atom masses is their row action on
the signed generator P−I. Its input row is itself the initial row times Pⁿ. -/
theorem source_marginal_forward_equation (S : SourceMarkovProcess Ω E) (n : ℕ) :
    let ν := fun (k : ℕ) (x : E) => (S.measure.map (fun ω => S.trajectory ω k)).real {x}
    let L := fun x y => (S.transition x y).toReal - (if x = y then 1 else 0 : ℝ)
    (∀ x, HasSum (fun z => ν 0 z * (countableKernelPower S.transition n z x).toReal) (ν n x)) ∧
    ∀ y, HasSum (fun x => ν n x * L x y) (ν (n + 1) y - ν n y) := by
  dsimp only
  constructor
  · intro x
    simpa only [Nat.zero_add] using source_marginal_convolution_hasSum S 0 n x
  · intro y
    let ν := fun x : E => (S.measure.map (fun ω => S.trajectory ω n)).real {x}
    apply hasSum_sub_identity_column ν
    simpa only [countableKernelPower_one, ν] using source_marginal_convolution_hasSum S n 1 y

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- The semigroup's forward difference at zero is P−I, and at every time it
is right multiplication by that same generator, for any stochastic matrix. -/
theorem source_kernel_discrete_generator (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    let T := fun n x y => (countableKernelPower K n x y).toReal
    let L := fun x y => (K x y).toReal - (if x = y then 1 else 0 : ℝ)
    (∀ x y, T 1 x y - T 0 x y = L x y) ∧
    ∀ n x y, HasSum (fun z => T n x z * L z y) (T (n + 1) x y - T n x y) := by
  dsimp only
  constructor
  · intro x y
    rw [countableKernelPower_one]
    by_cases h : x = y <;> simp [countableKernelPower, h]
  · intro n x y
    apply hasSum_sub_identity_column
    have hfinite : (∑' z, countableKernelPower K n x z * K z y) ≠ ⊤ := by
      change countableKernelPower K (n + 1) x y ≠ ⊤
      apply ENNReal.ne_top_of_tsum_ne_top (f := countableKernelPower K (n + 1) x) (a := y)
      rw [sourceKernelPower_row_sum K hK]
      simp
    have h := (ENNReal.summable_toReal hfinite).hasSum
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfinite)] at h
    simpa only [ENNReal.toReal_mul, countableKernelPower, countableKernelComp] using h

end ProSto.Markov
