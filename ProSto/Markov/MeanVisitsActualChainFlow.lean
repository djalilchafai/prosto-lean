import ProSto.Markov.MeanVisitsKernelTransition

/-!
# Kernel flow without a pointwise initial-state requirement

Source: `ch-markov.tex:rec-mux-inv`, lines 1779–1799. This repeats the
countable partition and Tonelli argument with its actual hypotheses. The
previous flow theorem included an unused globally pointwise first-return
premise, which cannot hold on the whole path space under the source law.
The stochastic source-chain assembly derives the one-step premise separately.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem shiftedVisits_eq_kernelFlow_without_firstReturn
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ)
    (K : E → E → ℝ≥0∞)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n))
    (hStep : WeakMarkovBeforeReturnStep P X T K)
    (y : E) :
    shiftedVisitsByEventSum P X T y =
      ∑' z : E, K z y * meanVisitsByEventSum P X T z := by
  classical
  have hVisitMeas (n : ℕ) (z : E) :
      MeasurableSet (visitBeforeReturnEvent X T n z) := by
    apply (hBeforeMeas n).inter
    exact (measurableSet_singleton z).preimage (hX n)
  have hShiftedMeas (n : ℕ) :
      MeasurableSet (shiftedVisitBeforeReturnEvent X T n y) := by
    apply (hBeforeMeas n).inter
    exact (measurableSet_singleton y).preimage (hX (n + 1))
  have hSliceMeas (n : ℕ) (z : E) :
      MeasurableSet {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    exact (hBeforeMeas n).inter ((measurableSet_singleton z).preimage (hX n) |>.inter
      ((measurableSet_singleton y).preimage (hX (n + 1))))
  have hSliceDisjoint (n : ℕ) : Pairwise (Function.onFun Disjoint fun z : E =>
      {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y}) := by
    intro z₁ z₂ hne
    change Disjoint
      ({ω | beforeReturnTime T n ω ∧ X n ω = z₁ ∧ X (n + 1) ω = y} : Set Ω)
      {ω | beforeReturnTime T n ω ∧ X n ω = z₂ ∧ X (n + 1) ω = y}
    rw [Set.disjoint_left]
    intro ω hz₁ hz₂
    apply hne
    exact hz₁.2.1.symm.trans hz₂.2.1
  have hDecomp (n : ℕ) :
      shiftedVisitBeforeReturnEvent X T n y =
        ⋃ z : E, {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    ext ω
    simp only [shiftedVisitBeforeReturnEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hn, hnext⟩
      exact ⟨X n ω, hn, rfl, hnext⟩
    · rintro ⟨z, hn, hz, hnext⟩
      exact ⟨hn, hnext⟩
  have hSliceSum (n : ℕ) :
      P (shiftedVisitBeforeReturnEvent X T n y) =
        ∑' z : E, P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    rw [hDecomp n, measure_iUnion (hSliceDisjoint n) (hSliceMeas n)]
  calc
    shiftedVisitsByEventSum P X T y
        = ∑' n : ℕ, ∑' z : E,
            P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} :=
              tsum_congr hSliceSum
    _ = ∑' z : E, ∑' n : ℕ,
          P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} :=
            ENNReal.tsum_comm
    _ = ∑' z : E, ∑' n : ℕ,
          K z y * P (visitBeforeReturnEvent X T n z) := by
            apply tsum_congr
            intro z
            apply tsum_congr
            intro n
            exact hStep n z y
    _ = ∑' z : E, K z y * meanVisitsByEventSum P X T z := by
          apply tsum_congr
          intro z
          simp only [meanVisitsByEventSum]
          exact ENNReal.tsum_mul_left


end ProSto.Markov
