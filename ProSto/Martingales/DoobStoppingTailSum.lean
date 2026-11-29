import ProSto.Martingales.DoobStoppedProcess

/-!
# Tail-sum identity for a discrete stopping time

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (ii)(c),
lines 676–677, where `∑_{k≥1} P(T≥k)` is identified with `E(T)`. We state
the expectation as an ENNReal lintegral, so the identity also applies before
finiteness is established. This is the monotone-sum identity used in the
Tonelli step; it does not include the increment bounds for `D`.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

/-- The expectation of an ℕ-valued stopping time is the sum of the tail
probabilities `P(T ≥ k)`, with the course's indexing starting at `k=1`. -/
theorem stoppingTime_lintegral_eq_tsum_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n}) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | n + 1 ≤ T ω} := by
  let A : ℕ → Set Ω := fun n => {ω | n + 1 ≤ T ω}
  let g : ℕ → Ω → ℝ≥0∞ := fun n => Set.indicator (A n) (fun _ => 1)
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have hcomp : A n = {ω | T ω ≤ n}ᶜ := by
      ext ω
      simp [A]
    rw [hcomp]
    exact ((ℱ.le n) _ (hT n)).compl
  have hpoint (ω : Ω) : ∑' n : ℕ, g n ω = (T ω : ℝ≥0∞) := by
    have hfinite : ∑ k ∈ Finset.range (T ω), g k ω = (T ω : ℝ≥0∞) := by
      generalize hval : T ω = m
      induction m with
      | zero => simp [g, A, hval]
      | succ t ih =>
          rw [Finset.sum_range_succ]
          have hterms : ∀ k ∈ Finset.range t, g k ω = 1 := by
            intro k hk
            have hk' : k < t := Finset.mem_range.mp hk
            have hkltT : k < T ω := by omega
            simp [g, A, hkltT]
          rw [Finset.sum_congr rfl hterms]
          simp [g, A, hval]
    rw [tsum_eq_sum (f := fun n => g n ω) (s := Finset.range (T ω))]
    · exact hfinite
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [g, A]
      omega
  have hterm (n : ℕ) : ∫⁻ ω, g n ω ∂μ = μ (A n) := by
    change ∫⁻ ω, Set.indicator (A n) (fun _ => (1 : ℝ≥0∞)) ω ∂μ = μ (A n)
    rw [lintegral_indicator (hA n)]
    simp
  have hfun : (fun ω => (T ω : ℝ≥0∞)) = fun ω => ∑' n : ℕ, g n ω := by
    funext ω
    exact (hpoint ω).symm
  rw [hfun, lintegral_tsum]
  · simp_rw [hterm]
    simp [A]
  · intro n
    exact (measurable_const.indicator (hA n)).aemeasurable

end ProSto.Martingales
