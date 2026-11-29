import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The variance identity in the L² martingale convergence proof

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1624–1639.

The course first proves that distinct martingale increments are orthogonal,
then sums their squared norms to compute the variance of a tail. This module
formalizes that exact finite orthogonal-sum identity in the Hilbert-space
language corresponding to `L²`. The conditional-expectation proof that
martingale increments satisfy the orthogonality premise, and the later
convergence argument, are separate steps and are not claimed here.
-/

open Filter
open scoped BigOperators Topology

namespace ProSto.Martingales

/-- The squared norm of a finite sum of pairwise orthogonal vectors is the sum
of their squared norms. This is the finite-sum identity used for martingale
increments in the proof of `martborL2`. -/
theorem squaredNorm_sum_of_pairwise_orthogonal
    {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (u : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → @inner ℝ H _ (u i) (u j) = 0) :
    @inner ℝ H _ (∑ i ∈ s, u i) (∑ i ∈ s, u i) =
      ∑ i ∈ s, @inner ℝ H _ (u i) (u i) := by
  classical
  rw [inner_sum]
  simp_rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    exact horth j hj i hi hji
  · intro hnot
    exact (hnot hi).elim

/-- The algebraic telescoping step that identifies the sum of one-step
increments with the martingale tail in the source. -/
theorem martingaleDifference_sum_Ico
    {H : Type*} [AddCommGroup H]
    (M : ℕ → H) (n m : ℕ) :
    (∑ k ∈ Finset.Ico n (n + m), (M (k + 1) - M k)) =
      M (n + m) - M n := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [Nat.add_assoc] using Finset.sum_range_sub (fun k => M (n + k)) m

/-- The source's formula for the squared `L²` norm of a martingale tail,
expressed as a Hilbert-space inner product. Pairwise orthogonality is explicit
here; deriving it from the martingale's conditional-expectation identity is a
separate probabilistic step. -/
theorem martingaleTail_inner_eq_sum_squared_increments
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℕ → H) (n m : ℕ)
    (horth : ∀ i ∈ Finset.Ico n (n + m), ∀ j ∈ Finset.Ico n (n + m),
      i ≠ j → @inner ℝ H _ (M (i + 1) - M i) (M (j + 1) - M j) = 0) :
    @inner ℝ H _ (M (n + m) - M n) (M (n + m) - M n) =
      ∑ k ∈ Finset.Ico n (n + m),
        @inner ℝ H _ (M (k + 1) - M k) (M (k + 1) - M k) := by
  rw [← martingaleDifference_sum_Ico M n m]
  exact squaredNorm_sum_of_pairwise_orthogonal
    (Finset.Ico n (n + m)) (fun k => M (k + 1) - M k) horth

/-- The source's summable-variance estimate makes the Hilbert-valued
martingale sequence Cauchy. The premises are exactly the two outputs of the
preceding source steps: summability of increment variances and the tail
variance identity. -/
theorem cauchySeq_of_summable_increment_variances
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℕ → H) (e : ℕ → ℝ)
    (he_nonneg : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hvariance : ∀ n m,
      @inner ℝ H _ (M (n + m) - M n) (M (n + m) - M n) =
        ∑ k ∈ Finset.Ico n (n + m), e k) :
    CauchySeq M := by
  have htail : Tendsto (fun n => ∑' k, e (k + n)) atTop (𝓝 0) := by
    simpa [Nat.add_comm] using tendsto_sum_nat_add e
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htail) (ε ^ 2) hεsq
  have hordered (p q : ℕ) (hp : N ≤ p) (hpq : p ≤ q) : dist (M p) (M q) < ε := by
    have hgap : p + (q - p) = q := Nat.add_sub_of_le hpq
    have hshift : Summable (fun k => e (p + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff p).2 he_sum
    have hfinite_le :
        (∑ k ∈ Finset.Ico p (p + (q - p)), e k) ≤ ∑' k, e (p + k) := by
      calc
        (∑ k ∈ Finset.Ico p (p + (q - p)), e k) =
            ∑ k ∈ Finset.range (q - p), e (p + k) := by
              rw [Finset.sum_Ico_eq_sum_range]
              simp
        _ ≤ ∑' k, e (p + k) :=
          hshift.sum_le_tsum (Finset.range (q - p)) (by
            intro k hk
            exact he_nonneg (p + k))
    have hvariance' := hvariance p (q - p)
    rw [hgap] at hvariance'
    have hnormSq : ‖M q - M p‖ ^ 2 = ∑ k ∈ Finset.Ico p q, e k := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [hgap] using hvariance'
    have htaille : ∑ k ∈ Finset.Ico p q, e k ≤ ∑' k, e (p + k) := by
      rw [← hgap]
      exact hfinite_le
    have htail_nonneg : 0 ≤ ∑' k, e (k + p) :=
      tsum_nonneg (fun k => he_nonneg (k + p))
    have hsmall' : (∑' k, e (k + p)) < ε ^ 2 := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg htail_nonneg] using hN p hp
    have hsmall : (∑' k, e (p + k)) < ε ^ 2 := by
      calc
        (∑' k, e (p + k)) = ∑' k, e (k + p) := by
          apply tsum_congr
          intro k
          rw [Nat.add_comm]
        _ < ε ^ 2 := hsmall'
    have hnorm_nonneg : 0 ≤ ‖M q - M p‖ := norm_nonneg _
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [hnormSq]
  refine ⟨N, ?_⟩
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact hordered m n hm hmn
  · simpa [dist_comm] using hordered n m hn hnm

/-- Completeness of `L²` turns the source's Cauchy estimate into a limit in
`L²`. The caller's Hilbert space is the real `L²` space; the assertion that
the limit belongs to `L²` is built into this representation. -/
theorem exists_l2_limit_of_summable_increment_variances
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : ℕ → H) (e : ℕ → ℝ)
    (he_nonneg : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hvariance : ∀ n m,
      @inner ℝ H _ (M (n + m) - M n) (M (n + m) - M n) =
        ∑ k ∈ Finset.Ico n (n + m), e k) :
    ∃ Mlim : H, Tendsto M atTop (𝓝 Mlim) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_increment_variances M e he_nonneg he_sum hvariance)

end ProSto.Martingales
