import ProSto.Markov.FiniteMarkovPoissonEquation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Uniqueness of the invariant law of an irreducible finite transition matrix via a
Liouville property (maximum principle). Source: `ch-markov.tex`, lines 3581–3596.
The transition matrix is an actual matrix `P : Matrix E E ℝ` with nonnegative entries
and rows summing to one; irreducibility is the source's: for all `x y` there is `n ≥ 1`
with `Pⁿ(x,y) > 0` (matrix power). -/
open Matrix Filter
open scoped Matrix
set_option linter.deprecated false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Source irreducibility with matrix powers. -/
def SourceMatrixIrreducibleK3 (P : Matrix E E ℝ) : Prop :=
  ∀ x y, ∃ n : ℕ, 1 ≤ n ∧ 0 < (P ^ n) x y

/-- The project's real kernel iterates are the matrix powers. -/
theorem realKernelPower_eq_matrix_pow_k3 (P : Matrix E E ℝ) (n : ℕ) :
    realKernelPower P n = P ^ n := by
  induction n with
  | zero => ext x y; simp [realKernelPower, Matrix.one_apply]
  | succ n ih =>
    ext x y
    simp only [realKernelPower, realKernelComp, tsum_fintype, ih, pow_succ, Matrix.mul_apply]

theorem sourceMatrixIrreducible_iff_k3 (P : Matrix E E ℝ) :
    SourceMatrixIrreducibleK3 P ↔ RealKernelIrreducible P := by
  simp [SourceMatrixIrreducibleK3, RealKernelIrreducible, realKernelPower_eq_matrix_pow_k3]

private theorem row_tsum_k3 (P : Matrix E E ℝ) (row : ∀ x, ∑ y, P x y = 1) :
    ∀ x, ∑' y, P x y = 1 := fun x => by simpa only [tsum_fintype] using row x

/-- The generator `L = P − I` as the linear map of the matrix `P − 1`. -/
theorem finiteMarkovGenerator_eq_toLin'_k3 (P : Matrix E E ℝ) :
    finiteMarkovGenerator P = (P - 1).toLin' := by
  simp [finiteMarkovGenerator, finiteMarkovOperator, Matrix.toLin'_one]

/-- Source line 3590 (and inspected refinement 3590–3596), Liouville property:
every function harmonic for an irreducible `P` on a finite `E` is constant
(no nonemptiness assumption: the statement is vacuous-free for every `E`). -/
theorem source_finite_liouville_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (hirr : SourceMatrixIrreducibleK3 P) (f : E → ℝ)
    (hf : P *ᵥ f = f) : ∀ x y, f x = f y := by
  intro x y
  obtain ⟨c, hc⟩ := finiteMarkov_harmonic_constant P pos (row_tsum_k3 P row)
    ((sourceMatrixIrreducible_iff_k3 P).1 hirr) x f hf
  rw [hc x, hc y]

/-- Source lines 3591–3592: on a nonempty finite `E` some `x` achieves `M = max f`. -/
theorem source_finite_max_attained_k3 [Nonempty E] (f : E → ℝ) :
    ∃ x, ∀ z, f z ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨x, fun z => hx ▸ Finset.le_sup' f (Finset.mem_univ z)⟩

/-- Source lines 3593–3596, the maximum-principle step. If `f` is harmonic for `P`, it is
harmonic for `Pⁿ`; if `x` is a maximum point, `y` satisfies `f(y) < M = f(x)` and
`Pⁿ(x,y) > 0`, then `f(x) = Pⁿ(x,y)f(y) + ∑_{z≠y} Pⁿ(x,z)f(z) < M`, a contradiction.
Irreducibility provides such `n ≥ 1` for every pair `(x,y)`. -/
theorem source_finite_maximum_principle_step_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (f : E → ℝ) (hf : P *ᵥ f = f) :
    (SourceMatrixIrreducibleK3 P → ∀ x y, ∃ n, 1 ≤ n ∧ 0 < (P ^ n) x y) ∧
    (∀ n, (P ^ n) *ᵥ f = f) ∧
    ∀ (x y : E) (n : ℕ), (∀ z, f z ≤ f x) → f y < f x → 0 < (P ^ n) x y →
      f x = ∑ z, (P ^ n) x z * f z ∧
      ∑ z, (P ^ n) x z * f z = (P ^ n) x y * f y + ∑ z ∈ Finset.univ.erase y, (P ^ n) x z * f z ∧
      ∑ z, (P ^ n) x z * f z < f x ∧ False := by
  have hpow (n : ℕ) : (P ^ n) *ᵥ f = f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hf, ih]
  refine ⟨fun h => h, hpow, fun x y n hmax hy hn => ?_⟩
  have hposn (z : E) : 0 ≤ (P ^ n) x z := by
    have := (realKernelPower_bounds_and_convolution_summable P pos (row_tsum_k3 P row)).1 n x z
    rw [realKernelPower_eq_matrix_pow_k3] at this; exact this.1
  have hrown : ∑ z, (P ^ n) x z = 1 := by
    have := finiteSource_realKernelPower_row_sum P (row_tsum_k3 P row) n x
    rw [realKernelPower_eq_matrix_pow_k3, tsum_fintype] at this; exact this
  have h1 : f x = ∑ z, (P ^ n) x z * f z := by
    have := congrFun (hpow n) x
    rw [← this]; rfl
  have h2 : ∑ z, (P ^ n) x z * f z = (P ^ n) x y * f y + ∑ z ∈ Finset.univ.erase y, (P ^ n) x z * f z :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
  have h3 : ∑ z, (P ^ n) x z * f z < f x := by
    have hlt : ∑ z, (P ^ n) x z * f z < ∑ z, (P ^ n) x z * f x := by
      apply Finset.sum_lt_sum
      · exact fun z _ => mul_le_mul_of_nonneg_left (hmax z) (hposn z)
      · exact ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_left hy hn⟩
    rwa [← Finset.sum_mul, hrown, one_mul] at hlt
  exact ⟨h1, h2, h3, by linarith⟩

/-- Source lines 3583–3586: `ker(L) = ℝ(1,…,1)ᵀ`, and in general (any stochastic matrix)
the Liouville property is sufficient for this equality. -/
theorem source_finite_generator_kernel_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) :
    ((∀ f : E → ℝ, P *ᵥ f = f → ∀ x y, f x = f y) →
      LinearMap.ker (P - 1).toLin' = Submodule.span ℝ {fun _ : E => (1 : ℝ)}) ∧
    (SourceMatrixIrreducibleK3 P →
      LinearMap.ker (P - 1).toLin' = Submodule.span ℝ {fun _ : E => (1 : ℝ)}) := by
  have suff : (∀ f : E → ℝ, P *ᵥ f = f → ∀ x y, f x = f y) →
      LinearMap.ker (P - 1).toLin' = Submodule.span ℝ {fun _ : E => (1 : ℝ)} := by
    intro hL
    apply le_antisymm
    · intro f hf
      have hh : P *ᵥ f = f := by
        have := LinearMap.mem_ker.mp hf
        rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
        exact this
      rcases isEmpty_or_nonempty E with hE | ⟨⟨z⟩⟩
      · have : f = 0 := funext fun x => (IsEmpty.false x).elim
        rw [this]; exact Submodule.zero_mem _
      · refine Submodule.mem_span_singleton.mpr ⟨f z, funext fun x => ?_⟩
        simp [hL f hh z x]
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero]
      ext x
      simp [Matrix.mulVec, dotProduct, row x]
  exact ⟨suff, fun hirr => suff (source_finite_liouville_k3 P pos row hirr)⟩

/-- Source line 3583 ("il est équivalent de l'établir pour `P`"): the eigenspaces of `Pᵀ`
and of `P` for the eigenvalue `1` have the same dimension (for every square matrix). -/
theorem source_transpose_eigenspace_finrank_k3 (P : Matrix E E ℝ) :
    Module.finrank ℝ (LinearMap.ker (Pᵀ - 1).toLin') =
      Module.finrank ℝ (LinearMap.ker (P - 1).toLin') := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Pᵀ - 1).toLin'
  have h2 := LinearMap.finrank_range_add_finrank_ker (P - 1).toLin'
  have hr : Module.finrank ℝ (LinearMap.range (Pᵀ - 1).toLin') =
      Module.finrank ℝ (LinearMap.range (P - 1).toLin') := by
    have := Matrix.rank_transpose (P - 1)
    rw [Matrix.transpose_sub, Matrix.transpose_one] at this
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin,
      Matrix.finrank_range_mulVecLin]
    exact this
  omega

/-- Source lines 3581–3586: for an irreducible transition matrix on a finite `E`, the
eigenspace of `Pᵀ` for the eigenvalue `1` is one-dimensional (as is `ker L`), and this
implies that `P` has at most one invariant law. -/
theorem source_finite_irreducible_at_most_one_invariant_law_k3 (P : Matrix E E ℝ)
    (pos : ∀ x y, 0 ≤ P x y) (row : ∀ x, ∑ y, P x y = 1) :
    (Module.finrank ℝ (LinearMap.ker (Pᵀ - 1).toLin') = 1 →
      ∀ p ∈ stdSimplex ℝ E, ∀ q ∈ stdSimplex ℝ E, p ᵥ* P = p → q ᵥ* P = q → p = q) ∧
    (SourceMatrixIrreducibleK3 P →
      (∀ p ∈ stdSimplex ℝ E, ∀ q ∈ stdSimplex ℝ E, p ᵥ* P = p → q ᵥ* P = q → p = q) ∧
      (Nonempty E → Module.finrank ℝ (LinearMap.ker (P - 1).toLin') = 1 ∧
        Module.finrank ℝ (LinearMap.ker (Pᵀ - 1).toLin') = 1)) := by
  have red : Module.finrank ℝ (LinearMap.ker (Pᵀ - 1).toLin') = 1 →
      ∀ p ∈ stdSimplex ℝ E, ∀ q ∈ stdSimplex ℝ E, p ᵥ* P = p → q ᵥ* P = q → p = q := by
    intro hdim p hp q hq hpP hqP
    have mem (r : E → ℝ) (hr : r ᵥ* P = r) : r ∈ LinearMap.ker (Pᵀ - 1).toLin' := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_transpose, hr, sub_self]
    have hp0 : p ≠ 0 := by
      intro h; have := hp.2; simp [h] at this
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨p, mem p hpP⟩ :
      LinearMap.ker (Pᵀ - 1).toLin') (fun h => hp0 (congrArg Subtype.val h))).1 hdim ⟨q, mem q hqP⟩
    have hc' : c • p = q := congrArg Subtype.val hc
    have hsum : c * 1 = 1 := by
      have := congrArg (fun r => ∑ x, r x) hc'
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
      rw [hp.2, hq.2] at this; exact this
    rw [← hc', show c = 1 by linarith, one_smul]
  refine ⟨red, fun hirr => ?_⟩
  have hk := (source_finite_generator_kernel_k3 P pos row).2 hirr
  have dims : Nonempty E → Module.finrank ℝ (LinearMap.ker (P - 1).toLin') = 1 ∧
      Module.finrank ℝ (LinearMap.ker (Pᵀ - 1).toLin') = 1 := by
    rintro ⟨z⟩
    have h1 : Module.finrank ℝ (LinearMap.ker (P - 1).toLin') = 1 := by
      rw [hk]
      apply finrank_span_singleton
      intro h
      exact one_ne_zero (congrFun h z)
    exact ⟨h1, (source_transpose_eigenspace_finrank_k3 P).trans h1⟩
  refine ⟨fun p hp q hq hpP hqP => ?_, dims⟩
  obtain ⟨z⟩ : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2; simp at this
  exact red (dims ⟨z⟩).2 p hp q hq hpP hqP

end ProSto.Markov
