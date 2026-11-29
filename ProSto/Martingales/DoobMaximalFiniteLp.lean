import ProSto.Martingales.DoobPowerMomentMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-horizon Doob maximal inequality in `Lᵖ`: moment and Hölder steps

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1557–1594.
The moment comparison below explicitly reuses
`positive_submartingale_rpow_moment_mono`. The final theorem formalizes the
source's Hölder step and the division by the maximal moment after `Y ∈ Lᵖ` is
given.

The remaining queue-integration chain (integrating (i), exchanging the two
integrals by Tonelli, and evaluating the truncated power integrals) is not
claimed here: the source weights a real tail inequality by a possibly singular
factor `r^(p-2)` at zero, and this project has no established bridge for that
weighted Tonelli calculation. The theorem therefore exposes its resulting
moment inequality as an explicit hypothesis instead of replacing that step.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The moment monotonicity used in `doobmaxineq` (ii), obtained by applying
the audited conditional-Jensen lemma at each finite time. -/
theorem positive_submartingale_finite_horizon_rpow_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) (n : ℕ)
    (hMomentN : Integrable (fun ω => X n ω ^ p) μ) :
    ∀ k ≤ n, Integrable (fun ω => X k ω ^ p) μ ∧
      ∫ ω, X k ω ^ p ∂μ ≤ ∫ ω, X n ω ^ p ∂μ := by
  intro k hkn
  exact positive_submartingale_rpow_moment_mono μ ℱ X hX hXnonneg p hp k n hkn hMomentN

/-- Hölder's inequality followed by the source's final division. The explicit
`hYmem` premise is the finiteness of the maximal `p`th moment established
before this step in the course. `hIntegratedTail` is the result of the
preceding queue integration and Tonelli calculation. -/
theorem doob_maximal_rpow_bound_of_integrated_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (p : ℝ) (hp : 1 < p)
    (hXnonneg : 0 ≤ᵐ[μ] X) (hYnonneg : 0 ≤ᵐ[μ] Y)
    (hXmem : MemLp X (ENNReal.ofReal p) μ)
    (hYmem : MemLp Y (ENNReal.ofReal p) μ)
    (hIntegratedTail :
      ∫ ω, Y ω ^ p ∂μ ≤ p / (p - 1) * ∫ ω, X ω * Y ω ^ (p - 1) ∂μ) :
    ∫ ω, Y ω ^ p ∂μ ≤ (p / (p - 1)) ^ p * ∫ ω, X ω ^ p ∂μ := by
  let q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hp
    · dsimp [q]
      field_simp
      ring
  have hq0 : 0 < q := by
    dsimp [q]
    positivity
  have hqenn : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_div_of_pos (by linarith : 0 < p - 1)]
  have hYpowMemNorm := hYmem.norm_rpow_div (ENNReal.ofReal (p - 1))
  have hYpowMem : MemLp (fun ω => Y ω ^ (p - 1)) (ENNReal.ofReal q) μ := by
    rw [← hqenn]
    apply (memLp_congr_ae ?_).mp hYpowMemNorm
    filter_upwards [hYnonneg] with ω hω
    rw [Real.norm_of_nonneg hω, ENNReal.toReal_ofReal (by positivity : 0 ≤ p - 1)]
  have hYpowNonneg : 0 ≤ᵐ[μ] fun ω => Y ω ^ (p - 1) := by
    filter_upwards [hYnonneg] with ω hω
    exact Real.rpow_nonneg hω _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hXnonneg hYpowNonneg
    hXmem hYpowMem
  have hMomentNonneg : 0 ≤ ∫ ω, Y ω ^ p ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hYnonneg] with ω hω
      exact Real.rpow_nonneg hω p)
  have hXMomentNonneg : 0 ≤ ∫ ω, X ω ^ p ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hXnonneg] with ω hω
      exact Real.rpow_nonneg hω p)
  have hProductMoment :
      (∫ ω, (Y ω ^ (p - 1)) ^ q ∂μ) = ∫ ω, Y ω ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hYnonneg] with ω hω
    rw [← Real.rpow_mul hω]
    congr 1
    dsimp [q]
    field_simp [ne_of_gt (by linarith : 0 < p - 1)]
  have hHolder' :
      ∫ ω, X ω * Y ω ^ (p - 1) ∂μ ≤
        (∫ ω, X ω ^ p ∂μ) ^ (1 / p) * (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := by
    calc
      ∫ ω, X ω * Y ω ^ (p - 1) ∂μ ≤
          (∫ ω, X ω ^ p ∂μ) ^ (1 / p) *
            (∫ ω, (Y ω ^ (p - 1)) ^ q ∂μ) ^ (1 / q) := hHolder
      _ = _ := by rw [hProductMoment]
  have hCombined :
      (∫ ω, Y ω ^ p ∂μ) ≤
        q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) *
          (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := by
    calc
      ∫ ω, Y ω ^ p ∂μ ≤ p / (p - 1) * ∫ ω, X ω * Y ω ^ (p - 1) ∂μ :=
        hIntegratedTail
      _ ≤ p / (p - 1) *
          ((∫ ω, X ω ^ p ∂μ) ^ (1 / p) * (∫ ω, Y ω ^ p ∂μ) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hHolder' (by positivity)
      _ = q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) *
          (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := by dsimp [q]; ring
  by_cases hYzero : ∫ ω, Y ω ^ p ∂μ = 0
  · rw [hYzero]
    positivity
  · have hYpos : 0 < ∫ ω, Y ω ^ p ∂μ := lt_of_le_of_ne hMomentNonneg (Ne.symm hYzero)
    have hRoot : (∫ ω, Y ω ^ p ∂μ) ^ (1 / p) ≤
        q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) := by
      have hDiv : (∫ ω, Y ω ^ p ∂μ) /
          (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) ≤
            q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hYpos (1 / q))).2 (by
          calc
            ∫ ω, Y ω ^ p ∂μ ≤
                q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) *
                  (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := hCombined
            _ = (q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p)) *
                  (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := by ring)
      have hexp : 1 - 1 / q = 1 / p := by
        dsimp [q]
        field_simp
        ring
      have hsub :
          (∫ ω, Y ω ^ p ∂μ) ^ (1 - 1 / q) =
            (∫ ω, Y ω ^ p ∂μ) /
              (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := by
        rw [Real.rpow_sub hYpos 1 (1 / q), Real.rpow_one]
      calc
        (∫ ω, Y ω ^ p ∂μ) ^ (1 / p) =
            (∫ ω, Y ω ^ p ∂μ) ^ (1 - 1 / q) := by rw [hexp]
        _ = (∫ ω, Y ω ^ p ∂μ) /
              (∫ ω, Y ω ^ p ∂μ) ^ (1 / q) := hsub
        _ ≤ q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p) := hDiv
    have hPowered := Real.rpow_le_rpow
      (Real.rpow_nonneg hMomentNonneg _)
      hRoot
      (le_of_lt hp0)
    have hLeftPower : ((∫ ω, Y ω ^ p ∂μ) ^ (1 / p)) ^ p =
        ∫ ω, Y ω ^ p ∂μ := by
      rw [← Real.rpow_mul hMomentNonneg]
      have hexponent : (1 / p) * p = 1 := by
        field_simp [ne_of_gt hp0]
      rw [hexponent]
      rw [Real.rpow_one]
    have hRightPower : (q * (∫ ω, X ω ^ p ∂μ) ^ (1 / p)) ^ p =
        q ^ p * ∫ ω, X ω ^ p ∂μ := by
      rw [Real.mul_rpow (le_of_lt hq0) (Real.rpow_nonneg hXMomentNonneg _),
        ← Real.rpow_mul hXMomentNonneg]
      congr 1
      have hexponent : (1 / p) * p = 1 := by
        field_simp [ne_of_gt hp0]
      rw [hexponent, Real.rpow_one]
    rw [hLeftPower, hRightPower] at hPowered
    simpa [q] using hPowered

end ProSto.Martingales
