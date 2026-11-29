import ProSto.Martingales.ContinuousLocalClockLevelMaximalTail
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-! A summable maximal-tail argument for actual dyadic clock levels.
The almost-sure envelope is derived from the intrinsic-pair energy estimates,
not supplied as an oscillation, convergence or maximal-bound contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

def continuousLocal_dyadicClockIndex (k : ℕ) : ℕ := 2^(k+1)-1

lemma continuousLocal_dyadicClockIndex_level (k : ℕ) :
    (continuousLocal_dyadicClockIndex k : ℝ)+1=(2 : ℝ)^(k+1) := by
  have hp : 0 < (2 : ℕ)^(k+1) := by positivity
  have he : continuousLocal_dyadicClockIndex k+1=(2 : ℕ)^(k+1) := by
    dsimp [continuousLocal_dyadicClockIndex]
    omega
  exact_mod_cast he

private lemma continuousLocal_dyadic_tail_ratio (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    (4*((continuousLocal_dyadicClockIndex k : ℝ)+1))/(δ*(2 : ℝ)^k)^2=
      (8/δ^2)*(1/2 : ℝ)^k := by
  rw [continuousLocal_dyadicClockIndex_level,pow_succ]
  rw [div_pow,one_pow]
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have h20 : (2 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  <;> ring

/-- For each positive error, almost every path eventually satisfies the
all-physical-time bound at every dyadic clock level. -/
theorem continuousLocal_dyadic_clock_eventually_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ t : ℝ≥0,
      |stoppedProcess M (brownianLevelHittingTime A ((2 : ℝ)^(k+1))) t ω| < δ*(2 : ℝ)^k := by
  let E : ℕ → Set Ω := fun k => {ω | ∃ t : ℝ≥0,
    δ*(2 : ℝ)^k ≤ |stoppedProcess M (brownianLevelHittingTime A ((2 : ℝ)^(k+1))) t ω|}
  let q : ℕ → ℝ := fun k => (8/δ^2)*(1/2 : ℝ)^k
  have hq : Summable q :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left _
  have hb (k : ℕ) : P (E k) ≤ ENNReal.ofReal (q k) := by
    have hh := continuousLocal_clockLevel_maximal_tail hcomplete hA hcM hM0 hcA hA0
      (continuousLocal_dyadicClockIndex k) (δ*(2 : ℝ)^k) (by positivity)
    rw [continuousLocal_dyadicClockIndex_level] at hh
    calc
      _ ≤ ENNReal.ofReal (4*(2 : ℝ)^(k+1))/ENNReal.ofReal ((δ*(2 : ℝ)^k)^2) := hh
      _ = ENNReal.ofReal (q k) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        simpa only [q,continuousLocal_dyadicClockIndex_level] using continuousLocal_dyadic_tail_ratio δ hδ k
  have hsum : (∑' k : ℕ, P (E k)) ≠ ∞ :=
    ne_top_of_le_ne_top hq.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with k hk
  intro t
  exact lt_of_not_ge (fun ht => hk ⟨t,ht⟩)

end
end ProSto.Martingales
