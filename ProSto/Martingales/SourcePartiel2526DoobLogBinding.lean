import ProSto.Martingales.SourcePartiel2526DoobLog

/-! Binding for the census record
`exercises:partiel-prosto-2025-2026.tex:logarithmic-Doob-maximal-bound`
(partiel-prosto-2025-2026.tex, exercise "Une forme logarithmique de l'inégalité
maximale de Doob", lines 223–240): for a nonnegative submartingale `(X_n)` on a
probability space and every `n`,
`E(max_{k ≤ n} X_k) ≤ e/(e-1) (1 + E(X_n log⁺ X_n))`.

The content is proved in the accepted module `SourcePartiel2526DoobLog`
(`source_partiel2526_doblog_q3`, `source_partiel2526_doblog_q3_lintegral`).
Here the maximum is written out explicitly (`Finset.sup'` over `k ≤ n`), and the
two forms are bundled: the unconditional `[0,∞]` (lintegral) form, which covers
the case `E(X_n log⁺ X_n) = ∞`, and the real form under integrability of
`X_n log⁺ X_n` (which makes the Bochner value non-junk; `max_{k≤n} X_k` is
always integrable, as shown alongside). -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace ProSto.Martingales

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- `X_n^*` of the accepted module is literally `max_{k ≤ n} X_k`. -/
theorem source_partiel2526_doblog_binding_star_eq (n : ℕ) (ω : Ω) :
    partiel2526DoobStar X n ω =
      (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => X k ω) := rfl

/-- Lines 223–240 (census `logarithmic-Doob-maximal-bound`):
`E(max_{k≤n} X_k) ≤ e/(e-1) (1 + E(X_n log⁺ X_n))` for a nonnegative submartingale,
in `[0,∞]` unconditionally, and as real expectations when `X_n log⁺ X_n` is
integrable (with `max_{k≤n} X_k` integrable). -/
theorem source_partiel2526_doblog_maximal_bound (hsub : Submartingale X 𝓕 μ)
    (hpos : 0 ≤ X) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal
        ((Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ)) ∧
    Integrable (fun ω =>
      (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)) μ ∧
    (Integrable (fun ω => X n ω * log⁺ (X n ω)) μ →
      ∫ ω, (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => X k ω) ∂μ ≤
        Real.exp 1 / (Real.exp 1 - 1) * (1 + ∫ ω, X n ω * log⁺ (X n ω) ∂μ)) :=
  ⟨source_partiel2526_doblog_q3_lintegral hsub hpos n,
   partiel2526DoobStar_integrable (partiel2526_meas hsub) hsub.integrable hpos n,
   fun hL => source_partiel2526_doblog_q3 hsub hpos n hL⟩

end ProSto.Martingales
