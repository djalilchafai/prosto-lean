import ProSto.Martingales.DoobFiniteMaximumPremises
import ProSto.Martingales.DoobQueueMomentTonelli
import ProSto.Martingales.DoobMaximalFiniteLp
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite-horizon Doob maximal inequality in `Lᵖ`

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1554–1594.
This module assembles the course's finite-moment branch: conditional Jensen
puts the finite maximum in `Lᵖ`; item (i) gives its threshold bound; Layercake
and Tonelli produce the integrated moment inequality; Hölder and the source's
division step give the stated constant. The hypothesis is the finite terminal
moment. The source's trivial infinite-moment branch and the infinite-horizon
extension are outside this theorem.
-/

open MeasureTheory

namespace ProSto.Martingales

private theorem doob_maximum_nonneg_of_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j) :
    ∀ n, 0 ≤ᵐ[μ] doobFiniteMaximum X n := by
  have hXall : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ X j ω := ae_all_iff.2 hXnonneg
  intro n
  filter_upwards [hXall] with ω hω
  induction n with
  | zero => simpa [doobFiniteMaximum] using hω 0
  | succ n ih => exact le_max_of_le_left ih

private theorem doob_maximum_measurable_of_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) :
    ∀ n, Measurable (doobFiniteMaximum X n) := by
  intro n
  induction n with
  | zero => exact (hX 0).mono (ℱ.le 0) |>.measurable
  | succ n ih =>
      exact ih.max ((hX (n + 1)).mono (ℱ.le (n + 1)) |>.measurable)

/-- The finite-horizon `Lᵖ` maximal inequality in the finite terminal-moment
case, proved in the order of `doobmaxineq` (ii). -/
theorem doob_maximal_finite_rpow_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p) (n : ℕ)
    (hMomentN : Integrable (fun ω => X n ω ^ p) μ) :
    ∫ ω, (doobFiniteMaximum X n ω) ^ p ∂μ ≤
      (p / (p - 1)) ^ p * ∫ ω, X n ω ^ p ∂μ := by
  let Y : Ω → ℝ := doobFiniteMaximum X n
  let ν : Measure Ω := μ.withDensity (fun ω => ENNReal.ofReal (X n ω))
  have hp0 : 0 < p := by linarith
  have hpminus : 0 < p - 1 := by linarith
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hHolderReal : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hp
    · dsimp [q]
      field_simp
      ring
  have hHolderENN : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    hHolderReal.ennrealOfReal

  have hYmem : MemLp Y (ENNReal.ofReal p) μ := by
    exact doob_finite_maximum_memLp μ ℱ X hX hXnonneg p hp n hMomentN
  have hYnonneg : 0 ≤ᵐ[μ] Y := by
    simpa [Y] using doob_maximum_nonneg_of_nonneg μ X hXnonneg n

  have hYmeas : Measurable Y := by
    exact doob_maximum_measurable_of_adapted ℱ X hX.1 n

  have hYνnonneg : 0 ≤ᵐ[ν] Y := by
    exact (withDensity_absolutelyContinuous μ
      (fun ω => ENNReal.ofReal (X n ω))).ae_le hYnonneg

  have hTail : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r * μ {ω | r ≤ Y ω} ≤ ν {ω | r ≤ Y ω} := by
    intro r hr
    exact doob_finite_maximum_weighted_tail μ ℱ X hX hXnonneg n r hr

  have hQueue := doob_queue_bound_implies_rpow_moment μ ν Y p hp
    hYnonneg hYνnonneg hYmeas.aemeasurable hYmeas.aemeasurable hTail

  have hXmem : MemLp (X n) (ENNReal.ofReal p) μ := by
    have hXstrong : AEStronglyMeasurable (X n) μ :=
      ((hX.1 n).mono (ℱ.le n)).aestronglyMeasurable
    have hpenn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hpennTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hNormMoment : Integrable (fun ω => ‖X n ω‖ ^ p) μ := by
      apply hMomentN.congr
      filter_upwards [hXnonneg n] with ω hω
      simp [Real.norm_eq_abs, abs_of_nonneg hω]
    apply (integrable_norm_rpow_iff hXstrong hpenn0 hpennTop).mp
    simpa [ENNReal.toReal_ofReal hp0.le] using hNormMoment

  have hYpowMemNorm := hYmem.norm_rpow_div (ENNReal.ofReal (p - 1))
  have hYpowMem : MemLp (fun ω => Y ω ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have hExp : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal q := by
      rw [ENNReal.ofReal_div_of_pos hpminus]
    rw [← hExp]
    apply (memLp_congr_ae ?_).mp hYpowMemNorm
    filter_upwards [hYnonneg] with ω hω
    rw [Real.norm_of_nonneg hω, ENNReal.toReal_ofReal hpminus.le]

  have hProductInt : Integrable (fun ω => X n ω * Y ω ^ (p - 1)) μ :=
    @MemLp.integrable_mul Ω mΩ μ ℝ inferInstance (ENNReal.ofReal p)
      (ENNReal.ofReal q) (X n) (fun ω => Y ω ^ (p - 1)) hXmem hYpowMem hHolderENN
  have hProductNonneg : 0 ≤ᵐ[μ] fun ω => X n ω * Y ω ^ (p - 1) := by
    filter_upwards [hXnonneg n, hYnonneg] with ω hXω hYω
    exact mul_nonneg hXω (Real.rpow_nonneg hYω _)
  have hYmomentInt : Integrable (fun ω => Y ω ^ p) μ := by
    have hpenn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hpennTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hNormMoment := hYmem.integrable_norm_rpow hpenn0 hpennTop
    apply hNormMoment.congr
    filter_upwards [hYnonneg] with ω hω
    rw [Real.norm_of_nonneg hω, ENNReal.toReal_ofReal hp0.le]
  have hYmomentNonneg : 0 ≤ᵐ[μ] fun ω => Y ω ^ p := by
    filter_upwards [hYnonneg] with ω hω
    exact Real.rpow_nonneg hω _

  have hWeightedMoment := doob_weighted_moment_eq_lintegral_product μ (X n) Y
    (p - 1) (hX.2.2 n) (hXnonneg n)
  have hIntegratedTail :
      ∫ ω, Y ω ^ p ∂μ ≤ p / (p - 1) *
        ∫ ω, X n ω * Y ω ^ (p - 1) ∂μ := by
    have hENN : ENNReal.ofReal (∫ ω, Y ω ^ p ∂μ) ≤
        ENNReal.ofReal (q * ∫ ω, X n ω * Y ω ^ (p - 1) ∂μ) := by
      calc
        ENNReal.ofReal (∫ ω, Y ω ^ p ∂μ) =
            ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hYmomentInt hYmomentNonneg
        _ ≤ ENNReal.ofReal q *
            ∫⁻ ω, ENNReal.ofReal (Y ω ^ (p - 1)) ∂ν := by
          simpa [q] using hQueue
        _ = ENNReal.ofReal (q *
            ∫ ω, X n ω * Y ω ^ (p - 1) ∂μ) := by
          rw [hWeightedMoment,
            ← ofReal_integral_eq_lintegral_ofReal hProductInt hProductNonneg,
            ← ENNReal.ofReal_mul hq0.le]
    have hRhsNonneg : 0 ≤ q * ∫ ω, X n ω * Y ω ^ (p - 1) ∂μ :=
      mul_nonneg hq0.le (integral_nonneg_of_ae hProductNonneg)
    have hReal := (ENNReal.ofReal_le_ofReal_iff hRhsNonneg).mp hENN
    simpa [q] using hReal

  exact doob_maximal_rpow_bound_of_integrated_tail μ (X n) Y p hp
    (hXnonneg n) hYnonneg hXmem hYmem hIntegratedTail

end ProSto.Martingales
