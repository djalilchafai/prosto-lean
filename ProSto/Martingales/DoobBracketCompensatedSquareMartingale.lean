import ProSto.Martingales.DoobDecompositionBracket

/-!
# The compensated square is a martingale

Source: `ch-martingales.tex:1398–1403`, proof of `doobdecomp` (iii),
especially lines 1471–1477. The course computes the conditional expectation
of each squared increment and identifies it with the conditional increment
of the square. Summing those conditional increments shows that
`Mₙ² - ⟨M⟩ₙ - M₀²` is a martingale. We reuse the already formalized one-step
conditional identity and make adaptation and integrability explicit.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory BigOperators

namespace ProSto.Martingales

/-- The martingale displayed in the course as `M² - ⟨M⟩ - M₀²`. -/
noncomputable def obliqueBracketCompensatedSquare
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2

/-- The finite-horizon compensated square is a martingale. The proof verifies
the one-step conditional increment using
`obliqueBracketIncrement_eq_condExp_square_sub`, then invokes the standard
adjacent-increment criterion for martingales. -/
theorem martingale_obliqueBracketCompensatedSquare
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    Martingale (obliqueBracketCompensatedSquare ℱ μ M) ℱ μ := by
  let Q := obliqueBracketCompensatedSquare ℱ μ M
  have hBracketMeas (n : ℕ) : StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M n) := by
    rw [obliqueBracket]
    refine Finset.stronglyMeasurable_sum (Finset.range n) fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
    simpa [obliqueBracketIncrement] using
      (stronglyMeasurable_condExp.mono (ℱ.mono hkn))
  have hQadapted : StronglyAdapted ℱ Q := by
    intro n
    change StronglyMeasurable[ℱ n]
      (fun ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2)
    have hMnSq : StronglyMeasurable[ℱ n] (fun ω => M n ω ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable (hM.stronglyMeasurable n)
    have hM0Sq : StronglyMeasurable[ℱ n] (fun ω => M 0 ω ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable
        ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)))
    exact (hMnSq.sub (hBracketMeas n)).sub hM0Sq
  have hBracketInt (n : ℕ) : Integrable (obliqueBracket ℱ μ M n) μ := by
    unfold obliqueBracket
    simpa only [obliqueBracketIncrement] using
      integrable_finsetSum' (Finset.range n) (fun k hk => by
        change Integrable
          (μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k]) μ
        exact integrable_condExp)
  have hQint (n : ℕ) : Integrable (Q n) μ := by
    dsimp [Q, obliqueBracketCompensatedSquare]
    exact ((hL2 n).integrable_sq).sub (hBracketInt n) |>.sub
      ((hL2 0).integrable_sq)
  have hStep (n : ℕ) :
      μ[Q (n + 1) - Q n | ℱ n] =ᵐ[μ] 0 := by
    let D : Ω → ℝ := fun ω => M (n + 1) ω ^ 2 - M n ω ^ 2
    let B : Ω → ℝ := obliqueBracketIncrement ℱ μ M n
    have hDint : Integrable D μ := by
      dsimp [D]
      exact (hL2 (n + 1)).integrable_sq.sub (hL2 n).integrable_sq
    have hBint : Integrable B μ := by
      dsimp [B, obliqueBracketIncrement]
      exact integrable_condExp
    have hQincrement : Q (n + 1) - Q n =ᵐ[μ] D - B := by
      filter_upwards with ω
      have hsum : obliqueBracket ℱ μ M (n + 1) ω =
          obliqueBracket ℱ μ M n ω + B ω := by
        simp [B, obliqueBracket, obliqueBracketIncrement, Finset.sum_range_succ]
      dsimp [Q, obliqueBracketCompensatedSquare, D]
      rw [hsum]
      ring
    have hCEsub := condExp_sub hDint hBint (ℱ n)
    have hBmeas : StronglyMeasurable[ℱ n] B := by
      simpa [B, obliqueBracketIncrement] using stronglyMeasurable_condExp
    have hBself : μ[B | ℱ n] = B :=
      condExp_of_stronglyMeasurable (ℱ.le n) hBmeas hBint
    have hBselfAE : μ[B | ℱ n] =ᵐ[μ] B :=
      Filter.Eventually.of_forall fun ω => congrFun hBself ω
    have hSource := obliqueBracketIncrement_eq_condExp_square_sub ℱ M hM hL2 n
    have hCEDzero : μ[D - B | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [hCEsub, hBselfAE, hSource] with ω hsub hself hsource
      change μ[D - B | ℱ n] ω = (μ[D | ℱ n] - μ[B | ℱ n]) ω at hsub
      rw [hsub]
      simp only [Pi.sub_apply, Pi.zero_apply]
      change μ[B | ℱ n] ω = B ω at hself
      change B ω = μ[D | ℱ n] ω at hsource
      rw [hself, hsource]
      ring
    exact (condExp_congr_ae hQincrement).trans hCEDzero
  exact martingale_of_condExp_sub_eq_zero_nat hQadapted hQint hStep

end ProSto.Martingales
