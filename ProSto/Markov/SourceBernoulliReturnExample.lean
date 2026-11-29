import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.SourceIrreducibleClassPartition
import ProSto.Markov.BernoulliTransientClassesSource
import ProSto.Markov.AbsorbingSingletonRecurrentClassSource
import ProSto.Markov.SourceKernelFinitePathSums

/-! Return, Green function and communicating classes of the Bernoulli chain,
`ch-markov.tex` lines 965–971. -/

open Set MeasureTheory
open scoped ENNReal
namespace ProSto.Markov

private theorem bernoulli_edge_step {p : ℝ} {x y : ℕ} (h : 0 < sourceBernoulliKernel p x y) :
    y = x ∨ y = x + 1 := by
  by_contra! hn
  simp [sourceBernoulliKernel, hn.1, hn.2] at h

/-- Under the law started at any x, a failure to return occurs precisely on
the probability-p first upward step, up to a null set. The trajectories are
almost surely nondecreasing, and every class is a transient singleton. -/
theorem bernoulli_positive_return_and_transient_class (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (x : ℕ) :
    let K := sourceBernoulliKernel p
    let row := sourceBernoulliKernel_rows p hp.le hp1
    let P := (canonicalSourceLawFrom K row x).measure
    (∀ᵐ w ∂P, Monotone w) ∧ P {w | actualPositiveHitTime x w = ⊤} = ENNReal.ofReal p ∧
    sourceStateTransient K row x ∧ sourceCommunicationClass K x = {x} ∧
    sourceIsTransientClass K row {x} := by
  dsimp only
  let K := sourceBernoulliKernel p
  let row := sourceBernoulliKernel_rows p hp.le hp1
  let P := (canonicalSourceLawFrom K row x).measure
  have he : ∀ᵐ w ∂P, ∀ n, 0 < K (w n) (w (n+1)) :=
    sourceMarkovProcess_estimP_positive_edges_ae (finiteSetCanonicalSourceProcess K row x)
  have hm : ∀ᵐ w ∂P, Monotone w := by
    filter_upwards [he] with w hw
    exact monotone_nat_of_le_succ (fun n => by rcases bernoulli_edge_step (hw n) with e | e <;> omega)
  have hi : ∀ᵐ w ∂P, w 0 = x := by
    let : IsProbabilityMeasure P := (canonicalSourceLawFrom K row x).probability
    apply (prob_compl_eq_zero_iff ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).2
    change P {w | w 0 = x} = 1
    simpa [P, countableKernelPower] using canonicalSourceLawFrom_marginal K row x 0 x
  have events : {w | actualPositiveHitTime x w = ⊤} =ᵐ[P] {w | w 1 = x+1} := by
    filter_upwards [hi, hm, he] with w hw0 mono edges
    apply propext
    have step := bernoulli_edge_step (edges 0)
    rw [hw0] at step
    constructor
    · intro ht
      rcases step with hold | jump
      · have hle := (actualPositiveHitTime_le_iff x w 1).mpr ⟨1, by decide, le_rfl, hold⟩
        simp [ht] at hle
      · exact jump
    · intro jump
      have nohit : ¬ ∃ n : ℕ, 0 < n ∧ w n = x := by
        rintro ⟨n, hn, hnx⟩
        have hle := mono (show 1 ≤ n from hn)
        omega
      simp [actualPositiveHitTime, actualFirstReturn, nohit]
  have hx := sourceBernoulliKernel_all_transient p hp hp1 x
  have cls := sourceBernoulliKernel_singleton_classes p x
  refine ⟨hm, ?_, hx, cls, (source_transientClass_iff_transient_representative _ _ _).mpr ⟨x, hx, cls⟩⟩
  change P {w | actualPositiveHitTime x w = ⊤} = _
  rw [measure_congr events]
  simpa [P, K, countableKernelPower_one, sourceBernoulliKernel] using
    canonicalSourceLawFrom_marginal K row x 1 (x+1)

/-- Only holds contribute to an n-step diagonal probability. The Green
series starting at time zero is finite for all 0 < p ≤ 1. -/
theorem bernoulli_diagonal_powers_and_finite_green (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (x : ℕ) :
    let K := sourceBernoulliKernel p
    (∀ n, countableKernelPower K n x x = ENNReal.ofReal (1-p) ^ n) ∧
    kernelGreenPotential K x x = (∑' n : ℕ, ENNReal.ofReal (1-p) ^ n) ∧
    kernelGreenPotential K x x < ⊤ := by
  dsimp only
  let K := sourceBernoulliKernel p
  have below (n : ℕ) : countableKernelPower K n (x+1) x = 0 := by
    by_cases hn : n = 0
    · simp [hn, countableKernelPower]
    · by_contra h
      exact sourceBernoulliKernel_no_backward p x (x+1) (by omega)
        ⟨n, Nat.pos_of_ne_zero hn, pos_iff_ne_zero.mpr h⟩
  have diag (n : ℕ) : countableKernelPower K n x x = ENNReal.ofReal (1-p) ^ n := by
    induction n with
    | zero => simp [countableKernelPower]
    | succ n ih =>
      rw [sourceKernelPower_left_recurrence]
      change (∑' y, sourceBernoulliKernel p x y * countableKernelPower K n y x) = _
      simp [sourceBernoulliKernel, add_mul, ite_mul, ENNReal.tsum_add, below, ih, pow_succ, mul_comm]
  exact ⟨diag, tsum_congr diag, (sourceStateTransient_iff_green _ _ x).mp
    (sourceBernoulliKernel_all_transient p hp hp1 x)⟩

/-- At p=0 the original realization stays at its initial state almost surely,
including for arbitrary initial distributions. Every state is absorbing and
is its own recurrence class, with infinite diagonal Green entry. -/
theorem bernoulli_zero_constant_absorbing_recurrent {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω ℕ) (hK : S.transition = sourceBernoulliKernel 0) :
    (∀ᵐ ω ∂S.measure, ∀ n, S.trajectory ω n = S.trajectory ω 0) ∧
    ∀ x, sourceKernelClassClosed S.transition S.transition_row_sum {x} ∧
      sourceCommunicationClass S.transition x = {x} ∧ sourceIsRecurrenceClass S.transition S.transition_row_sum {x} ∧
      kernelGreenPotential S.transition x x = ⊤ := by
  have diag (x : ℕ) : S.transition x x = 1 := by simp [hK, sourceBernoulliKernel]
  constructor
  · have hs := (source_closedSet_and_absorbingState_paths S).2
    filter_upwards [ae_all_iff.mpr (fun x : ℕ => hs x (diag x))] with ω hω n
    simpa using hω (S.trajectory ω 0) 0 n rfl
  · intro x
    have hc := (absorbingState_iff_diagonal_one _ S.transition_row_sum x).mpr (diag x)
    obtain ⟨rec, cls⟩ := canonical_absorbing_singleton_recurrentClass_source _ _ x hc
    exact ⟨hc, cls, (source_recurrenceClass_criterion_and_closed _ _ _).1.mpr ⟨x, rec, cls⟩,
      (sourceStateRecurrent_iff_green _ _ x).mp rec⟩

end ProSto.Markov
