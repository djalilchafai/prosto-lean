import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Orthogonality of square-integrable martingale increments

Source: `ch-martingales.tex`, proof of theorem `martborL2`, lines 1624–1629.
The proof conditions the later increment on the preceding sigma-algebra and
pulls the earlier, measurable increment out of the conditional expectation.
-/

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace ProSto.Martingales

/-- The `k`th increment with the course's indexing convention (`k ≥ 1`). -/
def martingaleIncrement {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  fun ω => M k ω - M (k - 1) ω

/-- Distinct increments of an L² martingale are orthogonal in expectation.
Both product integrability and the measurability needed to pull out the earlier
increment are derived in the proof. -/
theorem martingaleIncrement_integral_mul_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ] [SigmaFiniteFiltration μ ℱ]
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hL2 : ∀ j, MemLp (M j) 2 μ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Integrable (martingaleIncrement M k * martingaleIncrement M n) μ ∧
      ∫ ω, martingaleIncrement M k ω * martingaleIncrement M n ω ∂μ = 0 := by
  let d : ℕ → Ω → ℝ := martingaleIncrement M
  have hD2 (j : ℕ) : MemLp (d j) 2 μ := by
    dsimp [d, martingaleIncrement]
    exact (hL2 j).sub (hL2 (j - 1))
  have hDint (j : ℕ) : Integrable (d j) μ :=
    memLp_one_iff_integrable.1 ((hD2 j).mono_exponent one_le_two)
  have hprod : Integrable (d k * d n) μ := (hD2 k).integrable_mul (hD2 n)
  have hkn' : k ≤ n - 1 := by omega
  have hmeas : StronglyMeasurable[ℱ (n - 1)] (d k) := by
    dsimp [d, martingaleIncrement]
    have hkmeas := (hM.stronglyMeasurable k).mono (ℱ.mono hkn')
    have hkprev : k - 1 ≤ n - 1 := by omega
    have hkprevmeas := (hM.stronglyMeasurable (k - 1)).mono (ℱ.mono hkprev)
    exact hkmeas.sub hkprevmeas
  have hsub : μ[d n | ℱ (n - 1)] =ᵐ[μ]
      μ[M n | ℱ (n - 1)] - μ[M (n - 1) | ℱ (n - 1)] := by
    change μ[M n - M (n - 1) | ℱ (n - 1)] =ᵐ[μ]
      μ[M n | ℱ (n - 1)] - μ[M (n - 1) | ℱ (n - 1)]
    exact condExp_sub (hM.integrable n) (hM.integrable (n - 1)) (ℱ (n - 1))
  have hprev := condExp_of_stronglyMeasurable (ℱ.le (n - 1))
    (hM.stronglyMeasurable (n - 1)) (hM.integrable (n - 1))
  have hcond : μ[d n | ℱ (n - 1)] =ᵐ[μ] 0 := by
    filter_upwards [hsub, hM.condExp_ae_eq (show n - 1 ≤ n by omega)]
      with ω hsubω hmartω
    rw [hsubω]
    change μ[M n | ℱ (n - 1)] ω - μ[M (n - 1) | ℱ (n - 1)] ω = 0
    rw [hmartω, congrFun hprev ω]
    ring
  have hpull : μ[d k * d n | ℱ (n - 1)] =ᵐ[μ]
      d k * μ[d n | ℱ (n - 1)] := by
    exact condExp_mul_of_stronglyMeasurable_left hmeas hprod (hDint n)
  change Integrable (d k * d n) μ ∧
    ∫ ω, d k ω * d n ω ∂μ = 0
  refine ⟨hprod, ?_⟩
  calc
    ∫ ω, d k ω * d n ω ∂μ = ∫ ω, μ[d k * d n | ℱ (n - 1)] ω ∂μ := by
      symm
      exact integral_condExp (ℱ.le (n - 1))
    _ = ∫ ω, d k ω * μ[d n | ℱ (n - 1)] ω ∂μ := integral_congr_ae hpull
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hcond] with ω hω
      change μ[d n | ℱ (n - 1)] ω = 0 at hω
      simp [hω]

end ProSto.Martingales
