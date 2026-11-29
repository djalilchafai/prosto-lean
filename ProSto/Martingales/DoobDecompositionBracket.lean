import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Finite oblique bracket of a square-integrable martingale

Source: `ch-martingales.tex`, theorem `doobdecomp` (iii), lines 1365–1379 and
its proof at lines 1471–1481. The course indexes increments by `k ≥ 1` and
conditions on `F_{k-1}`. Here the increment with source index `k+1` is
`M (k+1) - M k`, conditioned on `F k`.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory BigOperators

namespace ProSto.Martingales

/-- The one-step increment of the oblique bracket at the source time `k+1`. -/
noncomputable def obliqueBracketIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k]

/-- Finite oblique bracket, summing source increments `1` through `n`. -/
noncomputable def obliqueBracket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, obliqueBracketIncrement ℱ μ M k

/-- The source's one-step conditional identity: the conditional variance of
an increment equals the conditional increment of the square. -/
theorem obliqueBracketIncrement_eq_condExp_square_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    obliqueBracketIncrement ℱ μ M k =ᵐ[μ]
      μ[(fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2) | ℱ k] := by
  let X : Ω → ℝ := M (k + 1)
  let Y : Ω → ℝ := M k
  let d : Ω → ℝ := X - Y
  let P : Ω → ℝ := Y * X
  have hXsq : Integrable (fun ω => X ω ^ 2) μ := by
    simpa [X] using (hL2 (k + 1)).integrable_sq
  have hYsq : Integrable (fun ω => Y ω ^ 2) μ := by
    simpa [Y] using (hL2 k).integrable_sq
  have hXY : Integrable (Y * X) μ := by
    exact (hL2 k).integrable_mul (hL2 (k + 1))
  have hdsq : Integrable (fun ω => d ω ^ 2) μ := by
    have hd : MemLp d 2 μ := by
      dsimp [d, X, Y]
      exact (hL2 (k + 1)).sub (hL2 k)
    exact hd.integrable_sq
  have hYmeas : StronglyMeasurable[ℱ k] Y := by
    simpa [Y] using hM.stronglyMeasurable k
  have hYsqMeas : StronglyMeasurable[ℱ k] (fun ω => Y ω ^ 2) := by
    exact (continuous_pow 2).comp_stronglyMeasurable hYmeas
  have hcondX : μ[X | ℱ k] =ᵐ[μ] Y := by
    simpa [X, Y] using hM.condExp_ae_eq (show k ≤ k + 1 by omega)
  have hcondYsqEq : μ[(fun ω => Y ω ^ 2) | ℱ k] = (fun ω => Y ω ^ 2) :=
    condExp_of_stronglyMeasurable (ℱ.le k) hYsqMeas hYsq
  have hcondYsq : μ[(fun ω => Y ω ^ 2) | ℱ k] =ᵐ[μ] (fun ω => Y ω ^ 2) :=
    Filter.Eventually.of_forall fun ω => congrFun hcondYsqEq ω
  have hpull : μ[P | ℱ k] =ᵐ[μ] Y * μ[X | ℱ k] := by
    simpa [P] using
    condExp_mul_of_stronglyMeasurable_left hYmeas hXY (hM.integrable (k + 1))
  have hrewrite :
      condExp (ℱ k) μ (fun ω => d ω ^ 2) =ᵐ[μ]
        condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P + (fun ω => Y ω ^ 2)) := by
    apply condExp_congr_ae
    filter_upwards with ω
    dsimp [d, P]
    ring
  have hsub :
      condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P) =ᵐ[μ]
        μ[(fun ω => X ω ^ 2) | ℱ k] - condExp (ℱ k) μ ((2 : ℝ) • P) := by
    exact condExp_sub hXsq (hXY.smul (2 : ℝ)) (ℱ k)
  have hsmul :
      condExp (ℱ k) μ ((2 : ℝ) • P) =ᵐ[μ] (2 : ℝ) • μ[P | ℱ k] := by
    simpa [P] using condExp_smul (2 : ℝ) (Y * X) (ℱ k)
  have hadd :
      condExp (ℱ k) μ (((fun ω => X ω ^ 2) - (2 : ℝ) • P) + (fun ω => Y ω ^ 2)) =ᵐ[μ]
        condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P) +
          μ[(fun ω => Y ω ^ 2) | ℱ k] := by
    exact condExp_add (hXsq.sub (hXY.smul (2 : ℝ))) hYsq (ℱ k)
  have hexpand :
      condExp (ℱ k) μ (fun ω => d ω ^ 2) =ᵐ[μ]
        μ[(fun ω => X ω ^ 2) | ℱ k] - (2 : ℝ) • μ[P | ℱ k] +
          μ[(fun ω => Y ω ^ 2) | ℱ k] := by
    filter_upwards [hrewrite, hadd, hsub, hsmul] with ω hrewω haddω hsubω hsmulω
    change condExp (ℱ k) μ (fun ω => d ω ^ 2) ω =
      condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P + (fun ω => Y ω ^ 2)) ω at hrewω
    change condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P + (fun ω => Y ω ^ 2)) ω =
      (condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P) +
        condExp (ℱ k) μ (fun ω => Y ω ^ 2)) ω at haddω
    change condExp (ℱ k) μ ((fun ω => X ω ^ 2) - (2 : ℝ) • P) ω =
      condExp (ℱ k) μ (fun ω => X ω ^ 2) ω - condExp (ℱ k) μ ((2 : ℝ) • P) ω at hsubω
    change condExp (ℱ k) μ ((2 : ℝ) • P) ω =
      (2 : ℝ) • condExp (ℱ k) μ P ω at hsmulω
    rw [hrewω, haddω]
    simp only [Pi.add_apply]
    rw [hsubω, hsmulω]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have htarget : condExp (ℱ k) μ (fun ω => d ω ^ 2) =ᵐ[μ]
      condExp (ℱ k) μ (fun ω => X ω ^ 2 - Y ω ^ 2) := by
    have hsubsqFun := condExp_sub hXsq hYsq (ℱ k)
    have hfunEq : (fun ω => X ω ^ 2 - Y ω ^ 2) =ᵐ[μ]
        (fun ω => X ω ^ 2) - (fun ω => Y ω ^ 2) := by
      filter_upwards with ω
      rfl
    have hsubsq :
        μ[(fun ω => X ω ^ 2 - Y ω ^ 2) | ℱ k] =ᵐ[μ]
          μ[(fun ω => X ω ^ 2) | ℱ k] - μ[(fun ω => Y ω ^ 2) | ℱ k] :=
      (condExp_congr_ae hfunEq).trans hsubsqFun
    filter_upwards [hexpand, hpull, hcondX, hcondYsq, hsubsq] with ω hexp hpullω hcondXω hcondYsqω hsubsqω
    change condExp (ℱ k) μ (fun ω => d ω ^ 2) ω =
      (μ[(fun ω => X ω ^ 2) | ℱ k] - (2 : ℝ) • μ[P | ℱ k] +
        μ[(fun ω => Y ω ^ 2) | ℱ k]) ω at hexp
    change μ[P | ℱ k] ω = Y ω * μ[X | ℱ k] ω at hpullω
    change μ[X | ℱ k] ω = Y ω at hcondXω
    change μ[(fun ω => Y ω ^ 2) | ℱ k] ω = Y ω ^ 2 at hcondYsqω
    change μ[(fun ω => X ω ^ 2 - Y ω ^ 2) | ℱ k] ω =
      μ[(fun ω => X ω ^ 2) | ℱ k] ω - μ[(fun ω => Y ω ^ 2) | ℱ k] ω at hsubsqω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hexp
    rw [hpullω, hcondXω, hcondYsqω] at hexp
    rw [hsubsqω]
    nlinarith [hexp]
  change condExp (ℱ k) μ (fun ω => (M (k + 1) ω - M k ω) ^ 2) =ᵐ[μ]
    condExp (ℱ k) μ (fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2)
  simpa [X, Y, d] using htarget

/-- Integrating the finite bracket gives the second-moment increase. The
one-step identity is integrated first, then its finite sum telescopes. -/
theorem integral_obliqueBracket_eq_secondMoment_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, obliqueBracket ℱ μ M n ω ∂μ =
      ∫ ω, M n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ := by
  let q : ℕ → ℝ := fun j => ∫ ω, M j ω ^ 2 ∂μ
  have hstep (k : ℕ) :
      ∫ ω, obliqueBracketIncrement ℱ μ M k ω ∂μ = q (k + 1) - q k := by
    calc
      ∫ ω, obliqueBracketIncrement ℱ μ M k ω ∂μ =
          ∫ ω, μ[(fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2) | ℱ k] ω ∂μ :=
        integral_congr_ae (obliqueBracketIncrement_eq_condExp_square_sub ℱ M hM hL2 k)
      _ = ∫ ω, M (k + 1) ω ^ 2 - M k ω ^ 2 ∂μ := integral_condExp (ℱ.le k)
      _ = q (k + 1) - q k := by
        rw [integral_sub (hL2 (k + 1)).integrable_sq (hL2 k).integrable_sq]
        
  calc
    ∫ ω, obliqueBracket ℱ μ M n ω ∂μ =
        ∑ k ∈ Finset.range n, ∫ ω, obliqueBracketIncrement ℱ μ M k ω ∂μ := by
          rw [obliqueBracket]
          simpa [obliqueBracketIncrement] using integral_finsetSum (Finset.range n) (fun k hk => by
            change Integrable (μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k]) μ
            exact integrable_condExp)
    _ = ∑ k ∈ Finset.range n, (q (k + 1) - q k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hstep k
    _ = q n - q 0 := Finset.sum_range_sub q n
    _ = ∫ ω, M n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ := by rfl

end ProSto.Martingales
