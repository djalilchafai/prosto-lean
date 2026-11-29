import ProSto.Brownian.QuadraticVariationFiniteSecondMoment
import ProSto.Brownian.IndependentIncrementSquareCrossExpectation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Basic

/-!
# `L²` membership of finite quadratic-variation errors

Source: the finite Gaussian moment and independence hypotheses used in
`ch-brownien.tex`, proof of `bmvar`, item (i), lines 524–544. This module
packages their finite-sum integrability consequences for the centered error.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option linter.style.haveILetI false

namespace ProSto.Brownian

/-- For a finite family of independent Gaussian increments, the centered sum
of their squared magnitudes belongs to `L²`. The fourth-moment membership of
each increment controls the diagonal terms; independence and integrability of
the individual squares control the cross terms. -/
theorem quadratic_variation_error_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (increment : ℕ → Ω → ℝ) (dt : ℕ → ℝ) (n : ℕ)
    (hProbability : IsProbabilityMeasure P)
    (hIndependent : ∀ m, iIndepFun (fun i : Fin m => increment i) P)
    (hStepLaw : ∀ i ∈ Finset.range n,
      HasLaw (increment i) (gaussianReal 0 (dt i).toNNReal) P)
    (u v : ℝ) :
    MemLp (fun ω => (∑ i ∈ Finset.range n, |increment i ω| ^ 2) - (v - u))
      (2 : ℝ≥0∞) P := by
  haveI : IsProbabilityMeasure P := hProbability
  have hFourth (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 4) P := by
    have hMem : MemLp (increment i) 4 P :=
      (hStepLaw i hi).hasGaussianLaw.memLp (by norm_num)
    exact hMem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hSquare (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω => |increment i ω| ^ 2) P := by
    have hMem := (hStepLaw i hi).hasGaussianLaw.memLp_two
    exact hMem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hPairIndependent (i j : ℕ) (hi : i ∈ Finset.range n)
      (hj : j ∈ Finset.range n) (hij : i ≠ j) :
      (increment i) ⟂ᵢ[P] (increment j) := by
    let fi : Fin n := ⟨i, Finset.mem_range.1 hi⟩
    let fj : Fin n := ⟨j, Finset.mem_range.1 hj⟩
    have hfinNe : fi ≠ fj := by
      intro heq
      exact hij (congrArg Fin.val heq)
    simpa [fi, fj] using (hIndependent n).indepFun hfinNe
  have hCross (j : ℕ) (hj : j ∈ Finset.range n)
      (i : ℕ) (hi : i ∈ Finset.range j) :
      Integrable (fun ω => |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    have hi' : i ∈ Finset.range n := Finset.mem_range.2
      (lt_trans (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
    exact (independent_square_cross_expectation P (increment i) (increment j)
      (hPairIndependent i j hi' hj (ne_of_lt (Finset.mem_range.1 hi)))
      (hSquare i hi') (hSquare j hj)).1
  let fourthSum : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 4
  let crossSum : Ω → ℝ := fun ω =>
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
      |increment i ω| ^ 2 * |increment j ω| ^ 2
  have hFourthSum : Integrable fourthSum P := by
    apply integrable_finsetSum
    intro i hi
    exact hFourth i hi
  have hCrossInner (j : ℕ) (hj : j ∈ Finset.range n) :
      Integrable (fun ω => ∑ i ∈ Finset.range j,
        |increment i ω| ^ 2 * |increment j ω| ^ 2) P := by
    apply integrable_finsetSum
    intro i hi
    exact hCross j hj i hi
  have hCrossSum : Integrable crossSum P := by
    apply integrable_finsetSum
    intro j hj
    exact hCrossInner j hj
  have hExpansionIntegrable : Integrable (fun ω => fourthSum ω + 2 * crossSum ω) P :=
    hFourthSum.add (hCrossSum.const_mul 2)
  have hExpansion (ω : Ω) :
      (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 =
        fourthSum ω + 2 * crossSum ω := by
    simpa [fourthSum, crossSum] using
      quadratic_variation_sum_square_expansion increment n ω
  have hQSquare : Integrable
      (fun ω => (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2) P :=
    hExpansionIntegrable.congr (Filter.Eventually.of_forall fun ω => (hExpansion ω).symm)
  have hQMeas : AEStronglyMeasurable
      (fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 2) P := by
    have hQae : AEMeasurable
        (fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 2) P :=
      (Finset.range n).aemeasurable_fun_sum fun i hi =>
        (hStepLaw i hi).aemeasurable.abs.pow_const 2
    exact hQae.aestronglyMeasurable
  have hQMem : MemLp
      (fun ω => ∑ i ∈ Finset.range n, |increment i ω| ^ 2)
      (2 : ℝ≥0∞) P :=
    (memLp_two_iff_integrable_sq hQMeas).2 hQSquare
  exact hQMem.sub (memLp_const (v - u))

end ProSto.Brownian
