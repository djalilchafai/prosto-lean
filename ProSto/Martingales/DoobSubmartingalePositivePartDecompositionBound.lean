import ProSto.Martingales.DoobSubmartingaleNegativePartBoundFromL1
import ProSto.Martingales.PositivePartSubmartingale
import ProSto.Martingales.DoobDecompositionExistence

/-!
# Doob decomposition bound for the positive part of a submartingale

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1864–1871.
The positive part is a submartingale. Its canonical Doob decomposition
`Xₙ⁺ = X₀⁺ + Mₙ + Aₙ` gives `E[Aₙ] = E[Xₙ⁺] - E[X₀⁺]`, which is bounded by
the source constant `supₖ E[|Xₖ|]`. -/

open MeasureTheory
open scoped ProbabilityTheory

namespace ProSto.Martingales

/-- The increasing part in the canonical Doob decomposition of a
submartingale's positive part has expectation bounded by the supremum of the
absolute expectations. The components are constructed by the finite
conditional-increment decomposition. -/
theorem submartingale_positivePart_decomposition_expectation_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hAbsBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ)) :
    ∃ A M : ℕ → Ω → ℝ,
      (∀ n ω, max (X n ω) 0 = max (X 0 ω) 0 + M n ω + A n ω) ∧
      (∀ n, ∫ ω, A n ω ∂μ ≤
        sSup (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ)) := by
  classical
  let Xplus : ℕ → Ω → ℝ := fun n ω => max (X n ω) 0
  have hXplusInt (n : ℕ) : Integrable (Xplus n) μ :=
    (hX.integrable n).pos_part
  have hXplusSub : Submartingale Xplus ℱ μ := by
    apply positivePart_of_submartingale_is_submartingale μ ℱ X hX
    exact hXplusInt
  rcases hXplusSub with ⟨hXplusAdapted, _, hXplusIntegrable⟩
  have hXplusStrong (n : ℕ) : StronglyMeasurable[ℱ n] (Xplus n) :=
    hXplusAdapted n
  obtain ⟨hA0, hM0, hAIntegrable, hAAdapted, hMIntegrable, hMAdapted,
      _hAPredictable, hMMartingale, hDecomposition⟩ :=
    doobDecomposition_exists_from_conditional_increments
      ℱ Xplus hXplusIntegrable hXplusStrong
  let A : ℕ → Ω → ℝ := doobExistencePredictablePart ℱ μ Xplus
  let M : ℕ → Ω → ℝ := doobExistenceMartingalePart ℱ μ Xplus
  have hMExpectation (n : ℕ) : ∫ ω, M n ω ∂μ = 0 := by
    have hConditional := hMMartingale.condExp_ae_eq (show 0 ≤ n by omega)
    calc
      ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae hConditional
      _ = 0 := by
        have hMZero : M 0 = fun _ : Ω => (0 : ℝ) := hM0
        rw [integral_congr_ae (Filter.Eventually.of_forall
          fun ω => congrFun hMZero ω)]
        simp
  have hAExpectationIdentity (n : ℕ) :
      ∫ ω, A n ω ∂μ =
        ∫ ω, Xplus n ω ∂μ - ∫ ω, Xplus 0 ω ∂μ := by
    have hPointwise : A n = fun ω => Xplus n ω - Xplus 0 ω - M n ω := by
      funext ω
      have h := hDecomposition n ω
      dsimp [A, M] at *
      dsimp [Xplus] at h
      linarith
    calc
      ∫ ω, A n ω ∂μ = ∫ ω, Xplus n ω - Xplus 0 ω - M n ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω =>
          congrFun hPointwise ω)
      _ = (∫ ω, Xplus n ω - Xplus 0 ω ∂μ) - ∫ ω, M n ω ∂μ :=
        integral_sub ((hXplusIntegrable n).sub (hXplusIntegrable 0))
          (hMIntegrable n)
      _ = ∫ ω, Xplus n ω ∂μ - ∫ ω, Xplus 0 ω ∂μ := by
        rw [integral_sub (hXplusIntegrable n) (hXplusIntegrable 0),
          hMExpectation n]
        ring
  have hPositiveLeAbs (n : ℕ) :
      ∫ ω, Xplus n ω ∂μ ≤ ∫ ω, |X n ω| ∂μ := by
    change ∫ ω, max (X n ω) 0 ∂μ ≤ ∫ ω, |X n ω| ∂μ
    apply integral_mono_ae (hXplusIntegrable n) (hX.integrable n).abs
    filter_upwards with ω
    by_cases h : 0 ≤ X n ω
    · change max (X n ω) 0 ≤ |X n ω|
      rw [max_eq_left h, abs_of_nonneg h]
    · have hlt : X n ω < 0 := lt_of_not_ge h
      change max (X n ω) 0 ≤ |X n ω|
      rw [max_eq_right (le_of_lt hlt), abs_of_neg hlt]
      exact neg_nonneg.mpr (le_of_lt hlt)
  have hPositiveLeSup (n : ℕ) :
      ∫ ω, Xplus n ω ∂μ ≤
        sSup (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ) :=
    le_trans (hPositiveLeAbs n)
      (le_csSup hAbsBounded (Set.mem_range_self n))
  have hInitialNonneg : 0 ≤ ∫ ω, Xplus 0 ω ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => le_max_right _ _)
  refine ⟨A, M, ?_, ?_⟩
  · intro n ω
    simpa [A, M, Xplus] using hDecomposition n ω
  · intro n
    rw [hAExpectationIdentity n]
    linarith [hPositiveLeSup n, hInitialNonneg]

end ProSto.Martingales
