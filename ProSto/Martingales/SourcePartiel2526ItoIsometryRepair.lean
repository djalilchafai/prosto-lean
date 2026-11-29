import ProSto.Martingales.SourcePartiel2526ItoIsometry

/-!
# Partiel 2025/2026, exercise 2: the one-step chain of the solution (lines 492–499)

Repair module for stage `partiel2526-ito-isometry-u7a`. Source index `n` is
`k+1` here, conditioning on `ℱ_k`; every link is an almost-sure equality:

`Δ⟨H·M⟩_{k+1} = E((H·M)_{k+1}² − (H·M)_k² | ℱ_k) = E((Δ(H·M)_{k+1})² | ℱ_k)
 = E(H_{k+1}²(ΔM_{k+1})² | ℱ_k) = H_{k+1}² E((ΔM_{k+1})² | ℱ_k)
 = H_{k+1}² E(Δ(M²)_{k+1} | ℱ_k) = H_{k+1}² Δ⟨M⟩_{k+1} = Δ(H²·⟨M⟩)_{k+1}`.
-/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem source_partiel2526_ito_bracket_chain [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (hB : ∃ C, ∀ k ω, |H k ω| ≤ C) (k : ℕ) :
    let X := discreteTransform H M
    (obliqueBracket ℱ μ X (k + 1) - obliqueBracket ℱ μ X k =ᵐ[μ]
      μ[fun ω => X (k + 1) ω ^ 2 - X k ω ^ 2 | ℱ k]) ∧
    (μ[fun ω => X (k + 1) ω ^ 2 - X k ω ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω => (X (k + 1) ω - X k ω) ^ 2 | ℱ k]) ∧
    (μ[fun ω => (X (k + 1) ω - X k ω) ^ 2 | ℱ k] =
      μ[fun ω => H (k + 1) ω ^ 2 * (M (k + 1) ω - M k ω) ^ 2 | ℱ k]) ∧
    (μ[fun ω => H (k + 1) ω ^ 2 * (M (k + 1) ω - M k ω) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω => H (k + 1) ω ^ 2 * μ[fun ω => (M (k + 1) ω - M k ω) ^ 2 | ℱ k] ω) ∧
    ((fun ω => H (k + 1) ω ^ 2 * μ[fun ω => (M (k + 1) ω - M k ω) ^ 2 | ℱ k] ω) =ᵐ[μ]
      fun ω => H (k + 1) ω ^ 2 * μ[fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2 | ℱ k] ω) ∧
    ((fun ω => H (k + 1) ω ^ 2 * μ[fun ω => M (k + 1) ω ^ 2 - M k ω ^ 2 | ℱ k] ω) =ᵐ[μ]
      fun ω => H (k + 1) ω ^ 2 * (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) ∧
    (fun ω => H (k + 1) ω ^ 2 * (obliqueBracket ℱ μ M (k + 1) ω - obliqueBracket ℱ μ M k ω)) =
      fun ω => discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) (k + 1) ω -
        discreteTransform (fun k ω => H k ω ^ 2) (obliqueBracket ℱ μ M) k ω := by
  intro X
  obtain ⟨hXm, hXL2, hterm, -⟩ := source_partiel2526_ito_transform_martingale ℱ M hM hL2 H hH hB
  have hincX : obliqueBracket ℱ μ X (k + 1) - obliqueBracket ℱ μ X k =
      obliqueBracketIncrement ℱ μ X k := by
    funext ω; exact sourceFootnote_obliqueBracket_increment ℱ X k ω
  have hX := obliqueBracketIncrement_eq_condExp_square_sub ℱ X hXm hXL2 k
  have hMsq := obliqueBracketIncrement_eq_condExp_square_sub ℱ M hM hL2 k
  refine ⟨by rw [hincX]; exact hX, hX.symm, ?_, ?_, ?_, ?_, ?_⟩
  · congr 1; funext ω
    simp only [X]; rw [partiel2526_transform_increment]; ring
  · exact condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := ℱ k)
      (f := fun ω => H (k + 1) ω ^ 2) (g := fun ω => (M (k + 1) ω - M k ω) ^ 2) ((hH k).pow 2)
      ((hterm k).integrable_sq.congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring))
      ((hL2 (k + 1)).sub (hL2 k)).integrable_sq
  · filter_upwards [hMsq] with ω hω
    simp only [obliqueBracketIncrement] at hω
    rw [hω]
  · filter_upwards [hMsq] with ω hω
    simp only [obliqueBracketIncrement] at hω
    rw [sourceFootnote_obliqueBracket_increment, obliqueBracketIncrement, hω]
  · funext ω
    rw [partiel2526_transform_increment, sourceFootnote_obliqueBracket_increment]

end ProSto.Martingales
