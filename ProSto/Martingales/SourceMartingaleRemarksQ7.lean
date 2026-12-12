import ProSto.Martingales.SourceBracketRemarks
import Mathlib.Probability.Martingale.Convergence

/-!
# Two facts quoted from Doob, and the compensated processes of `doobdecomp`

Source: `ch-martingales.tex`.

* Lines 145–167 (quotation from Doob's 1984 book). Its mathematical content:
  partial sums `∑_{j=0}^n y_j` of a sequence with
  `E(y_j | y_0, …, y_{j-1}) = 0` are martingales
  (`source_doob_quote_partial_sums_martingale`, for the natural filtration of
  `y`); and Ville's fact that almost every sample sequence of a positive
  martingale is bounded (`source_doob_quote_ville_bounded`, proved for
  nonnegative supermartingales, which include positive martingales). The rest
  of the quotation is history (names, dates, references).
* Lines 1397–1404: in (i) and (ii) `X - A - X_0` is a martingale and
  `E(A_n) = E(X_n) - E(X_0)`; in (iii) `M² - ⟨M⟩ - M_0²` is a martingale and
  `E(⟨M⟩_n) = E(M_n²) - E(M_0²)` (re-export of the accepted
  `source_doob_compensated_expectations`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lines 145–167 (Doob's quotation): partial sums `S_n = ∑_{j=0}^n y_j` of
integrable `y_j` with `E(y_j | y_0, …, y_{j-1}) = 0` for `j ≥ 1` form a martingale
for the natural filtration `σ(y_0, …, y_n)`. -/
theorem source_doob_quote_partial_sums_martingale (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → ℝ) (hm : ∀ j, StronglyMeasurable (y j)) (hi : ∀ j, Integrable (y j) μ)
    (hc : ∀ j, 1 ≤ j → μ[y j | Filtration.natural y hm (j - 1)] =ᵐ[μ] 0) :
    Martingale (fun n ω => ∑ j ∈ Finset.range (n + 1), y j ω) (Filtration.natural y hm) μ := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    exact (Filtration.stronglyAdapted_natural hm j).mono
      ((Filtration.natural y hm).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  · intro n
    exact integrable_finsetSum _ fun j _ => hi j
  · intro i
    have h : ((fun ω => ∑ j ∈ Finset.range (i + 1 + 1), y j ω) -
        fun ω => ∑ j ∈ Finset.range (i + 1), y j ω) = y (i + 1) := by
      funext ω; simp [Finset.sum_range_succ _ (i + 1)]
    rw [h]
    simpa using hc (i + 1) (by omega)

/-- Lines 145–167 (Doob's quotation, Ville's fact): almost every sample
sequence of a positive martingale is bounded. Proved for every a.s.
nonnegative supermartingale. -/
theorem source_doob_quote_ville_bounded (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Supermartingale X ℱ μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] X n) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ n, |X n ω| ≤ C := by
  have hsub : Submartingale (-X) ℱ μ := hX.neg
  have hbdd : ∀ n, eLpNorm ((-X) n) 1 μ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm]
    have h1 : (∫⁻ ω, ‖(-X) n ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ := by
      refine lintegral_congr_ae ((hnn n).mono fun ω h => ?_)
      simp only [Pi.neg_apply, eNorm_neg, Real.eNorm_eq_ofReal_abs, abs_of_nonneg h]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hX.integrable n) (hnn n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hX.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simpa using this
    exact (hsub.integrable n).aestronglyMeasurable
  filter_upwards [hsub.exists_ae_tendsto_of_bdd ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)] with ω ⟨c, hc⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (Metric.isBounded_range_of_tendsto _ hc)
  refine ⟨C, fun n => ?_⟩
  have := hC ⟨n, rfl⟩
  simpa [Real.dist_eq, abs_neg] using this

/-- Lines 1397–1404 (re-export of `source_doob_compensated_expectations`). -/
theorem source_compensated_processes_remark [IsProbabilityMeasure (μ : Measure Ω)]
    (ℱ : Filtration ℕ mΩ) :
    (∀ X : ℕ → Ω → ℝ, (∀ n, Integrable (X n) μ) → (∀ n, StronglyMeasurable[ℱ n] (X n)) →
      Martingale (fun n ω => X n ω - doobExistencePredictablePart ℱ μ X n ω - X 0 ω) ℱ μ ∧
      ∀ n, ∫ ω, doobExistencePredictablePart ℱ μ X n ω ∂μ =
        ∫ ω, X n ω ∂μ - ∫ ω, X 0 ω ∂μ) ∧
    (∀ M : ℕ → Ω → ℝ, Martingale M ℱ μ → (∀ n, MemLp (M n) 2 μ) →
      Martingale (fun n ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2) ℱ μ ∧
      ∀ n, ∫ ω, obliqueBracket ℱ μ M n ω ∂μ = ∫ ω, M n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ) :=
  source_doob_compensated_expectations ℱ

end ProSto.Martingales
