import ProSto.Martingales.SourceBracketRemarks
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Footnote, lines 1368–1369: `⟨M⟩` must not be confused with `[M]`

Source: `ch-martingales.tex:1368–1369`. The right bracket is
`sourceRightBracket` (`[M]ₙ = ∑_{k=1}^n (M_k - M_{k-1})²`). Example: on four
equally likely points, a centred step `Z ∈ {1, -1, 2, -2}`, `M₀ = 0`,
`Mₙ = Z` for `n ≥ 1`, filtration `ℱ₀ = {∅, Ω}`, `ℱₙ` discrete for `n ≥ 1`.
`M` is a square-integrable martingale, `⟨M⟩₁ = E Z² = 5/2` everywhere while
`[M]₁ = Z² ∈ {1, 4}`, so `[M]₁ ≠ ⟨M⟩₁` everywhere (probability one).
-/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Martingales

/-- The uniform probability on four points. -/
def bracketExampleP : Measure (Fin 4) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))

instance : IsProbabilityMeasure bracketExampleP := by
  unfold bracketExampleP
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp
  exact ENNReal.div_self (by norm_num) (by simp)

/-- The centred step `1, -1, 2, -2`. -/
def bracketExampleZ : Fin 4 → ℝ := ![1, -1, 2, -2]

/-- `M₀ = 0`, `Mₙ = Z` for `n ≥ 1`. -/
def bracketExampleM (n : ℕ) : Fin 4 → ℝ := if n = 0 then 0 else bracketExampleZ

/-- `ℱ₀` trivial, `ℱₙ` discrete for `n ≥ 1`. -/
def bracketExampleF : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact bot_le
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := fun s _ => MeasurableSet.of_discrete

theorem bracketExample_integral (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂bracketExampleP = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [bracketExampleP, Measure.real, Fin.sum_univ_four]
  ring

theorem bracketExample_condExp_zero (f : Fin 4 → ℝ) :
    bracketExampleP[f | bracketExampleF 0] = fun _ => (f 0 + f 1 + f 2 + f 3) / 4 := by
  have : (bracketExampleF 0 : MeasurableSpace (Fin 4)) = ⊥ := by
    change (if (0 : ℕ) = 0 then ⊥ else ⊤ : MeasurableSpace (Fin 4)) = ⊥; simp
  rw [this, condExp_bot, bracketExample_integral]

/-- Footnote, lines 1368–1369. -/
theorem source_oblique_ne_right_bracket :
    Martingale bracketExampleM bracketExampleF bracketExampleP ∧
    (∀ n, MemLp (bracketExampleM n) 2 bracketExampleP) ∧
    (∀ ω, obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω = 5 / 2) ∧
    (∀ ω, sourceRightBracket bracketExampleM 1 ω = bracketExampleZ ω ^ 2) ∧
    (∀ ω, sourceRightBracket bracketExampleM 1 ω ≠
      obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω) ∧
    bracketExampleP {ω | sourceRightBracket bracketExampleM 1 ω ≠
      obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω} = 1 := by
  have hint : ∀ n, Integrable (bracketExampleM n) bracketExampleP := fun n => Integrable.of_finite
  have hsm : ∀ n, StronglyMeasurable[bracketExampleF n] (bracketExampleM n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp only [bracketExampleM, ite_true]; exact stronglyMeasurable_zero
    · have : (bracketExampleF n : MeasurableSpace (Fin 4)) = ⊤ := by
        change (if n = 0 then ⊥ else ⊤ : MeasurableSpace (Fin 4)) = ⊤; simp [hn]
      rw [this]; exact StronglyMeasurable.of_discrete
  have hob : ∀ ω, obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω = 5 / 2 := by
    intro ω
    simp only [obliqueBracket, obliqueBracketIncrement, Finset.range_one, Finset.sum_singleton]
    rw [bracketExample_condExp_zero]
    simp [bracketExampleM, bracketExampleZ]; norm_num
  have hR : ∀ ω, sourceRightBracket bracketExampleM 1 ω = bracketExampleZ ω ^ 2 := by
    intro ω; simp [sourceRightBracket, bracketExampleM]
  have hne : ∀ ω, sourceRightBracket bracketExampleM 1 ω ≠
      obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω := by
    intro ω; rw [hR, hob]; fin_cases ω <;> simp [bracketExampleZ] <;> norm_num
  refine ⟨?_, fun n => MemLp.of_discrete, hob, hR, hne, ?_⟩
  · refine martingale_of_condExp_sub_eq_zero_nat hsm hint fun i => ?_
    by_cases hi : i = 0
    · subst hi
      rw [bracketExample_condExp_zero]
      exact Eventually.of_forall fun ω => by simp [bracketExampleM, bracketExampleZ]
    · have hi1 : i + 1 ≠ 0 := by omega
      have hz : bracketExampleM (i + 1) - bracketExampleM i = 0 := by
        simp [bracketExampleM, hi, hi1]
      rw [hz, condExp_zero]
  · have : {ω | sourceRightBracket bracketExampleM 1 ω ≠
        obliqueBracket bracketExampleF bracketExampleP bracketExampleM 1 ω} = Set.univ :=
      Set.eq_univ_of_forall hne
    rw [this, measure_univ]

end ProSto.Martingales
