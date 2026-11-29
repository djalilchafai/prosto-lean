import ProSto.Poisson.GammaConvolutionLaw
import Mathlib.Probability.Independence.Basic

/-!
# Laws of finite sums of independent exponential variables

Source: `ch-poisson.tex`, preliminary assertion in the proof of
`mix-gam-negbin`, lines 1376–1378. The induction uses the source's density
convolution step through `GammaConvolutionLaw`.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

private def partialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range n, X i ω

/-- The sum of the first `n+1` members of an independent family, each with
exponential law of rate `rate`, has Gamma law of shape `n+1`. -/
theorem hasLaw_partialSum_exp_iid
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (rate : ℝ) (hrate : 0 < rate)
    (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, HasLaw (X i) (ProbabilityTheory.expMeasure rate) μ) :
    ∀ n, HasLaw (partialSum X (n + 1))
      (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) μ := by
  intro n
  induction n with
  | zero =>
      have hsum : partialSum X 1 = X 0 := by
        funext ω
        simp [partialSum]
      rw [hsum]
      simpa [ProbabilityTheory.expMeasure, Nat.cast_zero] using hLaw 0
  | succ n ih =>
      have hind : IndepFun (partialSum X (n + 1)) (X (n + 1)) μ := by
        have hsumInd := hIndep.indepFun_finsetSum_of_notMem₀
          (fun i => (hLaw i).aemeasurable)
          (s := Finset.range (n + 1)) (i := n + 1) (by simp)
        have heq : partialSum X (n + 1) =
            (∑ i ∈ Finset.range (n + 1), X i) := by
          funext ω
          simp [partialSum]
        rw [heq]
        exact hsumInd
      have hstep := hasLaw_add_gamma_exp_of_independent μ
        (partialSum X (n + 1)) (X (n + 1)) n rate hrate ih (hLaw (n + 1)) hind
      have hsum : partialSum X (n + 2) =
          partialSum X (n + 1) + X (n + 1) := by
        funext ω
        simp [partialSum, Finset.sum_range_succ]
      rw [hsum]
      convert hstep using 1 <;> congr 1 <;> push_cast <;> ring

end ProSto.Poisson
