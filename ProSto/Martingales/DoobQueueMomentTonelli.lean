import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Integrating the tail bound in Doob's (L^p) argument

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1561–1578.
The source multiplies `r μ(Y ≥ r) ≤ ν(Y ≥ r)` by `p r^(p-2)`, integrates
over positive `r`, and uses Tonelli to turn the two tail integrals into
truncated integrals from `0` to `Y`.  Here `ν` is the measure with density
`X` in the source application, so `ν {Y ≥ r}` represents
`∫ X 1_{Y≥r} dμ`.  The generic layer-cake identity used below is Mathlib's
Tonelli/Fubini calculation for precisely these truncated integrals; the
module does not invoke Doob's final maximal inequality.
-/

open MeasureTheory Set

namespace ProSto.Martingales

/-- The queue-to-moment step in `doobmaxineq` (ii).  The hypothesis is the
source's integrated bound at each threshold, written with the ENNReal tail
masses so Tonelli applies directly.  In the course application, `ν` is
`μ.withDensity (ENNReal.ofReal ∘ X)`. -/
theorem doob_queue_bound_implies_rpow_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (Y : Ω → ℝ) (p : ℝ)
    (hp : 1 < p)
    (hYμ : 0 ≤ᵐ[μ] Y) (hYν : 0 ≤ᵐ[ν] Y)
    (hYμmeas : AEMeasurable Y μ) (hYνmeas : AEMeasurable Y ν)
    (hTail : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r * μ {ω | r ≤ Y ω} ≤ ν {ω | r ≤ Y ω}) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ ω, ENNReal.ofReal (Y ω ^ (p - 1)) ∂ν := by
  have hp0 : 0 < p := by linarith
  have hpminus : 0 < p - 1 := by linarith
  have hμlayer := lintegral_rpow_eq_lintegral_meas_le_mul μ hYμ hYμmeas hp0
  have hνlayer := lintegral_rpow_eq_lintegral_meas_le_mul ν hYν hYνmeas hpminus
  have hWeighted :
      ∫⁻ r in Ioi (0 : ℝ),
          μ {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 1)) ≤
        ∫⁻ r in Ioi (0 : ℝ),
          ν {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 2)) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with r hr
    have hr' : 0 < r := Set.mem_Ioi.mp hr
    have hstep := mul_le_mul_of_nonneg_right (hTail r hr')
      (show 0 ≤ ENNReal.ofReal (r ^ (p - 2)) from bot_le)
    have hpowReal : r * r ^ (p - 2) = r ^ (p - 1) := by
      calc
        r * r ^ (p - 2) = r ^ (1 : ℝ) * r ^ (p - 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
        _ = r ^ ((1 : ℝ) + (p - 2)) := by rw [← Real.rpow_add hr']
        _ = r ^ (p - 1) := by congr 1; ring
    have hpow : ENNReal.ofReal r * ENNReal.ofReal (r ^ (p - 2)) =
        ENNReal.ofReal (r ^ (p - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r), hpowReal]
    calc
      μ {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 1)) =
          (ENNReal.ofReal r * μ {ω | r ≤ Y ω}) * ENNReal.ofReal (r ^ (p - 2)) := by
            rw [← hpow]
            ac_rfl
      _ ≤ ν {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 2)) := hstep
  have hpcoeff : ENNReal.ofReal p =
      ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / (p - 1))]
    congr 1
    field_simp
  rw [show p - 1 - 1 = p - 2 by ring] at hνlayer
  rw [hμlayer, hνlayer]
  calc
    ENNReal.ofReal p *
        ∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 1))
      ≤ ENNReal.ofReal p *
        ∫⁻ r in Ioi (0 : ℝ), ν {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 2)) :=
          by simpa [mul_comm] using
            (mul_le_mul_left hWeighted (ENNReal.ofReal p))
    _ = ENNReal.ofReal (p / (p - 1)) *
        (ENNReal.ofReal (p - 1) *
          ∫⁻ r in Ioi (0 : ℝ), ν {ω | r ≤ Y ω} * ENNReal.ofReal (r ^ (p - 2))) := by
          rw [hpcoeff]
          ac_rfl

end ProSto.Martingales
