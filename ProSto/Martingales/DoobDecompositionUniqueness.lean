import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Uniqueness in the discrete Doob decomposition

Source: `ch-martingales.tex:1438–1449`. We formalize only the uniqueness
argument. In the source's indexing, predictability of `A` means that
`A (n+1)` is measurable with respect to `F n`. Conditioning the decomposition
increment then removes the martingale increment and leaves `A (n+1)-A n`.
Finite summation identifies `A` with the source's conditional-increment sum,
and the original decomposition then determines `M`. No existence argument
is included.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory BigOperators

namespace ProSto.Martingales

/-- The source formula for the predictable component, summing conditional
expectations of increments over indices `0,…,n-1`. -/
noncomputable def doobPredictableCandidate
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k]

/-- If `X=X₀+M+A`, with `M` a martingale and `A` predictable with `A₀=0`,
then `A` is forced to equal the conditional-increment sum in the course.
Integrability of `A` is derived from the decomposition; equality is almost
everywhere because conditional expectations are defined up to null sets. -/
theorem doobPredictableComponent_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X M A : ℕ → Ω → ℝ)
    (hXint : ∀ n, Integrable (X n) μ)
    (hM : Martingale M ℱ μ)
    (hApredictable : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1)))
    (hAzero : A 0 = 0)
    (hDecomp : ∀ n, X n =ᵐ[μ]
      (fun ω => X 0 ω + M n ω + A n ω)) :
    ∀ n, A n =ᵐ[μ] doobPredictableCandidate ℱ μ X n := by
  have hAint (n : ℕ) : Integrable (A n) μ := by
    have hAE : A n =ᵐ[μ] fun ω => X n ω - X 0 ω - M n ω := by
      filter_upwards [hDecomp n] with ω hdecomp
      change X n ω = X 0 ω + M n ω + A n ω at hdecomp
      linarith
    have hDifference : Integrable
        (fun ω => X n ω - X 0 ω - M n ω) μ :=
      ((hXint n).sub (hXint 0)).sub (hM.integrable n)
    exact (integrable_congr hAE).2 hDifference
  have hAmeas (n : ℕ) : StronglyMeasurable[ℱ n] (A n) := by
    cases n with
    | zero => simpa [hAzero] using (stronglyMeasurable_zero : StronglyMeasurable[ℱ 0] (fun _ : Ω => (0 : ℝ)))
    | succ n => exact (hApredictable n).mono (ℱ.mono (by omega))
  have hStep (k : ℕ) :
      μ[(fun ω => X (k + 1) ω - X k ω) | ℱ k] =ᵐ[μ] A (k + 1) - A k := by
    let dX : Ω → ℝ := fun ω => X (k + 1) ω - X k ω
    let dM : Ω → ℝ := fun ω => M (k + 1) ω - M k ω
    let dA : Ω → ℝ := fun ω => A (k + 1) ω - A k ω
    have hdXint : Integrable dX μ := by
      dsimp [dX]
      exact (hXint (k + 1)).sub (hXint k)
    have hdMint : Integrable dM μ := by
      dsimp [dM]
      exact (hM.integrable (k + 1)).sub (hM.integrable k)
    have hdAint : Integrable dA μ := by
      dsimp [dA]
      exact (hAint (k + 1)).sub (hAint k)
    have hdecompIncrement : dX =ᵐ[μ] dM + dA := by
      filter_upwards [hDecomp (k + 1), hDecomp k] with ω hnext hprev
      change X (k + 1) ω = X 0 ω + M (k + 1) ω + A (k + 1) ω at hnext
      change X k ω = X 0 ω + M k ω + A k ω at hprev
      dsimp [dX, dM, dA]
      rw [hnext, hprev]
      ring
    have hDMcond : μ[dM | ℱ k] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
      have hnext := hM.condExp_ae_eq (show k ≤ k + 1 by omega)
      have hprevEq := condExp_of_stronglyMeasurable (ℱ.le k)
        (hM.stronglyMeasurable k) (hM.integrable k)
      have hprev : μ[M k | ℱ k] =ᵐ[μ] M k :=
        Filter.Eventually.of_forall fun ω => congrFun hprevEq ω
      filter_upwards [hsub, hnext, hprev] with ω hsubω hnextω hprevω
      change μ[dM | ℱ k] ω = μ[M (k + 1) | ℱ k] ω - μ[M k | ℱ k] ω at hsubω
      change μ[M (k + 1) | ℱ k] ω = M k ω at hnextω
      change μ[M k | ℱ k] ω = M k ω at hprevω
      rw [hnextω, hprevω] at hsubω
      simpa using hsubω
    have hdAmeas : StronglyMeasurable[ℱ k] dA := by
      dsimp [dA]
      exact (hApredictable k).sub (hAmeas k)
    have hdAcondEq : μ[dA | ℱ k] = dA :=
      condExp_of_stronglyMeasurable (ℱ.le k) hdAmeas hdAint
    have hdAcond : μ[dA | ℱ k] =ᵐ[μ] dA :=
      Filter.Eventually.of_forall fun ω => congrFun hdAcondEq ω
    have hadd := condExp_add hdMint hdAint (ℱ k)
    have hdecompCE : μ[dX | ℱ k] =ᵐ[μ] μ[dM + dA | ℱ k] :=
      condExp_congr_ae (m := ℱ k) hdecompIncrement
    filter_upwards [hdecompCE, hadd, hDMcond, hdAcond] with ω hdecompCEω haddω hDMω hdAω
    change μ[dX | ℱ k] ω = μ[dM + dA | ℱ k] ω at hdecompCEω
    change μ[dM + dA | ℱ k] ω =
      (μ[dM | ℱ k] + μ[dA | ℱ k]) ω at haddω
    change μ[dM | ℱ k] ω = 0 at hDMω
    change μ[dA | ℱ k] ω = dA ω at hdAω
    change μ[dX | ℱ k] ω = dA ω
    rw [hdecompCEω, haddω]
    simp [Pi.add_apply, hDMω, hdAω]
  intro n
  induction n with
  | zero =>
      simp [doobPredictableCandidate, hAzero]
  | succ n ih =>
      have hsumStep : doobPredictableCandidate ℱ μ X (n + 1) =ᵐ[μ]
          doobPredictableCandidate ℱ μ X n +
            μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] := by
        simp [doobPredictableCandidate, Finset.sum_range_succ]
      filter_upwards [ih, hsumStep, hStep n] with ω hprev hsum hstep
      rw [hsum]
      change A (n + 1) ω = doobPredictableCandidate ℱ μ X n ω +
        μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] ω
      rw [hstep, ← hprev]
      simp

/-- Once `A` is identified, the decomposition fixes the martingale component
as `Xₙ-X₀-Aₙ`, exactly as at the end of the source uniqueness argument. -/
theorem doobMartingaleComponent_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X M A : ℕ → Ω → ℝ)
    (hXint : ∀ n, Integrable (X n) μ)
    (hM : Martingale M ℱ μ)
    (hApredictable : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1)))
    (hAzero : A 0 = 0)
    (hDecomp : ∀ n, X n =ᵐ[μ]
      (fun ω => X 0 ω + M n ω + A n ω)) :
    ∀ n, M n =ᵐ[μ] fun ω => X n ω - X 0 ω - doobPredictableCandidate ℱ μ X n ω := by
  have hAeq := doobPredictableComponent_unique ℱ X M A hXint hM
    hApredictable hAzero hDecomp
  intro n
  filter_upwards [hDecomp n, hAeq n] with ω hdecomp hAeq
  change X n ω = X 0 ω + M n ω + A n ω at hdecomp
  change A n ω = doobPredictableCandidate ℱ μ X n ω at hAeq
  rw [hAeq] at hdecomp
  linarith

end ProSto.Martingales
