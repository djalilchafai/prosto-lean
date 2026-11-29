import ProSto.Martingales.SourcePartiel2526WaldCounterexamples

/-!
# Partiel 2025/2026, exercise 3: the literally true middle link of lines 550–551

Repair module for stage `partiel2526-wald-solution-slips-u7c`. In the printed
chain `⟨M^T⟩_n = B = C = ⟨M⟩_{T∧n}` (lines 549–552), with
`B = ∑_{k=1}^n E(M_{T∧k} − M_{T∧(k−1)} | ℱ_{k−1})` and
`C = ∑_{k=1}^{T∧n} E(M_k − M_{k−1} | ℱ_{k−1}) = ∑_{k=1}^n 1_{T≥k} E(M_k − M_{k−1} | ℱ_{k−1})`,
the link `B = C` is true: both vanish almost surely (the outer links are false,
see `source_partiel2526_wald_printed_bracket_counterexample`).
-/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem source_partiel2526_wald_printed_bracket_middle_link [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    (∑ k ∈ Finset.range n,
        μ[fun ω => stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω | ℱ k]) =ᵐ[μ]
      ∑ k ∈ Finset.range n, {ω | (k : WithTop ℕ) < T ω}.indicator
        (μ[fun ω => M (k + 1) ω - M k ω | ℱ k]) ∧
    (∑ k ∈ Finset.range n,
        μ[fun ω => stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω | ℱ k]) =ᵐ[μ] 0 ∧
    (∑ k ∈ Finset.range n, {ω | (k : WithTop ℕ) < T ω}.indicator
        (μ[fun ω => M (k + 1) ω - M k ω | ℱ k])) =ᵐ[μ] 0 := by
  have hMT := (source_partiel2526_wald_stopped_L2_martingale ℱ M hM hL2 hT).1
  have hB : (∑ k ∈ Finset.range n,
      μ[fun ω => stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω | ℱ k]) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr fun k => partiel2526_condExp_increment_zero ℱ _ hMT k]
      with ω hω
    simp [Finset.sum_apply, hω]
  have hC : (∑ k ∈ Finset.range n, {ω | (k : WithTop ℕ) < T ω}.indicator
      (μ[fun ω => M (k + 1) ω - M k ω | ℱ k])) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr fun k => partiel2526_condExp_increment_zero ℱ M hM k]
      with ω hω
    simp [Finset.sum_apply, Set.indicator, hω]
  exact ⟨hB.trans hC.symm, hB, hC⟩

end ProSto.Martingales
