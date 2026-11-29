import ProSto.Martingales.SourceMartingaleRemarksQ7
import Mathlib.Probability.BorelCantelli

/-!
# Doob's quotation: sums of independent centred variables (repair)

Source: `ch-martingales.tex`, lines 145–167 (quotation from Doob's 1984 book):
“… the condition `E(y_j | y_0, …, y_{j-1}) = 0` so that the sums arose as
generalizations of sums of independent random variables with zero means.”

Independent integrable centred `y_j` satisfy `E(y_j | y_0, …, y_{j-1}) = 0` a.s.
for every `j ≥ 1`, hence (by `source_doob_quote_partial_sums_martingale`)
their partial sums are martingales for the natural filtration: the
conditional condition generalizes the independent centred case.
-/

open MeasureTheory ProbabilityTheory Filter

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lines 145–167: independent, integrable, centred `y_j` satisfy
`E(y_j | y_0, …, y_{j-1}) = 0` a.s. (`j ≥ 1`), so their partial sums
`∑_{j=0}^n y_j` form a martingale for `σ(y_0, …, y_n)`. -/
theorem source_doob_quote_independent_centred (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → ℝ) (hm : ∀ j, StronglyMeasurable (y j)) (hind : iIndepFun y μ)
    (hi : ∀ j, Integrable (y j) μ) (hc : ∀ j, ∫ ω, y j ω ∂μ = 0) :
    (∀ j, 1 ≤ j → μ[y j | Filtration.natural y hm (j - 1)] =ᵐ[μ] 0) ∧
    Martingale (fun n ω => ∑ j ∈ Finset.range (n + 1), y j ω) (Filtration.natural y hm) μ := by
  have hcond : ∀ j, 1 ≤ j → μ[y j | Filtration.natural y hm (j - 1)] =ᵐ[μ] 0 := by
    intro j hj
    have h := condExp_indep_eq (hm j).measurable.comap_le ((Filtration.natural y hm).le (j - 1))
      (comap_measurable (y j)).stronglyMeasurable
      (hind.indep_comap_natural_of_lt hm (by omega : j - 1 < j))
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp [hc j]
  exact ⟨hcond, source_doob_quote_partial_sums_martingale μ y hm hi hcond⟩

end ProSto.Martingales
