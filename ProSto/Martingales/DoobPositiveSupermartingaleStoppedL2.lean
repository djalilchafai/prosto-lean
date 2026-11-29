import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The stopped square bound in the positive-supermartingale proof

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1764–1777.
After stopping, the course expands `Y²` for `Y = Y₀ + M + A`. Terms with
one martingale increment vanish because the other factor is predictable;
terms involving the increasing process are nonnegative. This module proves
the resulting finite-horizon bound under explicit hypotheses for the stopped
decomposition. It does not construct the truncation time or derive its
predictability and boundedness from the original process.
-/

open MeasureTheory
open scoped ProbabilityTheory BigOperators

namespace ProSto.Martingales

private noncomputable def stoppedEnergyIncrement
    {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  fun ω => (M (k + 1) ω - M k ω) ^ 2

/-- In the finite stopped Doob decomposition `Y = Y₀ + M + A`, with `M` a
martingale and `A` predictable increasing, the sum of squared martingale
increments is bounded in expectation by the second moment of the stopped
submartingale. The final `≤ 1` is the source bound `0 ≤ Y ≤ 1`. -/
theorem stopped_martingale_increment_energy_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Y M A : ℕ → Ω → ℝ) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (hDecomp : ∀ k, Y k =ᵐ[μ] fun ω => Y 0 ω + M k ω + A k ω)
    (hYAdapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hAPredictable : ∀ k,
      StronglyMeasurable[ℱ k] (fun ω => A (k + 1) ω - A k ω))
    (hAMono : ∀ k, A k ≤ᵐ[μ] A (k + 1))
    (hYNonneg : ∀ k, 0 ≤ᵐ[μ] Y k)
    (hYLeOne : ∀ k, Y k ≤ᵐ[μ] 1)
    (hYL2 : ∀ k, MemLp (Y k) 2 μ)
    (hML2 : ∀ k, MemLp (M k) 2 μ)
    (hAL2 : ∀ k, MemLp (A k) 2 μ) :
    ∫ ω, ∑ k ∈ Finset.range n,
      stoppedEnergyIncrement M k ω ∂μ ≤ 1 := by
  let dM : ℕ → Ω → ℝ := fun k ω => M (k + 1) ω - M k ω
  let dA : ℕ → Ω → ℝ := fun k ω => A (k + 1) ω - A k ω
  have hdM2 (k : ℕ) : MemLp (dM k) 2 μ := by
    dsimp [dM]
    exact (hML2 (k + 1)).sub (hML2 k)
  have hdA2 (k : ℕ) : MemLp (dA k) 2 μ := by
    dsimp [dA]
    exact (hAL2 (k + 1)).sub (hAL2 k)
  have hdMInt (k : ℕ) : Integrable (dM k) μ :=
    memLp_one_iff_integrable.1 ((hdM2 k).mono_exponent one_le_two)
  have hdAInt (k : ℕ) : Integrable (dA k) μ :=
    memLp_one_iff_integrable.1 ((hdA2 k).mono_exponent one_le_two)
  have hCrossYInt (k : ℕ) : Integrable (Y k * dM k) μ :=
    (hYL2 k).integrable_mul (hdM2 k)
  have hCrossAInt (k : ℕ) : Integrable (dA k * dM k) μ :=
    (hdA2 k).integrable_mul (hdM2 k)
  have hYdAInt (k : ℕ) : Integrable (Y k * dA k) μ :=
    (hYL2 k).integrable_mul (hdA2 k)
  have hStepCE (k : ℕ) : μ[dM k | ℱ k] =ᵐ[μ] 0 := by
    have hsub : μ[dM k | ℱ k] =ᵐ[μ]
        μ[M (k + 1) | ℱ k] - μ[M k | ℱ k] := by
      exact condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
    have hnext := hM.condExp_ae_eq (show k ≤ k + 1 by omega)
    have hnowEq := condExp_of_stronglyMeasurable (ℱ.le k)
      (hM.stronglyMeasurable k) (hM.integrable k)
    have hnow : μ[M k | ℱ k] =ᵐ[μ] M k :=
      Filter.Eventually.of_forall fun ω => congrFun hnowEq ω
    filter_upwards [hsub, hnext, hnow] with ω hsubω hnextω hnowω
    change μ[dM k | ℱ k] ω =
      μ[M (k + 1) | ℱ k] ω - μ[M k | ℱ k] ω at hsubω
    change μ[M (k + 1) | ℱ k] ω = M k ω at hnextω
    change μ[M k | ℱ k] ω = M k ω at hnowω
    rw [hnextω, hnowω] at hsubω
    simpa using hsubω
  have hCrossYZero (k : ℕ) : ∫ ω, Y k ω * dM k ω ∂μ = 0 := by
    have hpull : μ[Y k * dM k | ℱ k] =ᵐ[μ]
        Y k * μ[dM k | ℱ k] :=
      condExp_mul_of_stronglyMeasurable_left (hYAdapted k)
        (hCrossYInt k) (hdMInt k)
    calc
      ∫ ω, Y k ω * dM k ω ∂μ = ∫ ω, μ[Y k * dM k | ℱ k] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le k)
      _ = ∫ ω, Y k ω * μ[dM k | ℱ k] ω ∂μ := integral_congr_ae hpull
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hStepCE k] with ω hω
        simp [hω]
  have hCrossAZero (k : ℕ) : ∫ ω, dA k ω * dM k ω ∂μ = 0 := by
    have hpull : μ[dA k * dM k | ℱ k] =ᵐ[μ]
        dA k * μ[dM k | ℱ k] :=
      condExp_mul_of_stronglyMeasurable_left (hAPredictable k)
        (hCrossAInt k) (hdMInt k)
    calc
      ∫ ω, dA k ω * dM k ω ∂μ = ∫ ω, μ[dA k * dM k | ℱ k] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le k)
      _ = ∫ ω, dA k ω * μ[dM k | ℱ k] ω ∂μ := integral_congr_ae hpull
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hStepCE k] with ω hω
        simp [hω]
  have hYdANonneg (k : ℕ) : 0 ≤ ∫ ω, Y k ω * dA k ω ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hYNonneg k, hAMono k] with ω hy hA
    have hda : 0 ≤ dA k ω := by
      dsimp [dA]
      exact sub_nonneg.mpr hA
    exact mul_nonneg hy hda
  have hdASqNonneg (k : ℕ) : 0 ≤ ∫ ω, (dA k ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg (dA k ω)
  have hStepIdentity (k : ℕ) :
      ∫ ω, (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2 ∂μ =
        ∫ ω, (dM k ω) ^ 2 ∂μ +
          2 * ∫ ω, Y k ω * dA k ω ∂μ +
          ∫ ω, (dA k ω) ^ 2 ∂μ := by
    have hdecompSucc := hDecomp (k + 1)
    have hdecompNow := hDecomp k
    have hstepAE : Y (k + 1) - Y k =ᵐ[μ] dM k + dA k := by
      filter_upwards [hdecompSucc, hdecompNow] with ω hsucc hnow
      change Y (k + 1) ω = Y 0 ω + M (k + 1) ω + A (k + 1) ω at hsucc
      change Y k ω = Y 0 ω + M k ω + A k ω at hnow
      dsimp [dM, dA]
      linarith
    have hsumAE :
        (fun ω => (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2) =ᵐ[μ]
          fun ω => 2 * (Y k ω * dM k ω) + 2 * (Y k ω * dA k ω) +
            (dM k ω) ^ 2 + 2 * (dA k ω * dM k ω) + (dA k ω) ^ 2 := by
      filter_upwards [hstepAE] with ω hstep
      dsimp [dM, dA] at hstep
      change Y (k + 1) ω - Y k ω =
        (M (k + 1) ω - M k ω) + (A (k + 1) ω - A k ω) at hstep
      have hsucc : Y (k + 1) ω = Y k ω + dM k ω + dA k ω := by
        dsimp [dM, dA]
        linarith
      rw [hsucc]
      ring
    have hIntStep : Integrable
        (fun ω => (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2) μ :=
      (hYL2 (k + 1)).integrable_sq.sub (hYL2 k).integrable_sq
    have hdmSq : Integrable (fun ω => (dM k ω) ^ 2) μ :=
      (hdM2 k).integrable_sq
    have hdaSq : Integrable (fun ω => (dA k ω) ^ 2) μ :=
      (hdA2 k).integrable_sq
    have hlin := integral_congr_ae hsumAE
    let f₁ : Ω → ℝ := fun ω => 2 * (Y k ω * dM k ω)
    let f₂ : Ω → ℝ := fun ω => 2 * (Y k ω * dA k ω)
    let f₃ : Ω → ℝ := fun ω => (dM k ω) ^ 2
    let f₄ : Ω → ℝ := fun ω => 2 * (dA k ω * dM k ω)
    let f₅ : Ω → ℝ := fun ω => (dA k ω) ^ 2
    have hf₁ : Integrable f₁ μ := (hCrossYInt k).const_mul 2
    have hf₂ : Integrable f₂ μ := (hYdAInt k).const_mul 2
    have hf₃ : Integrable f₃ μ := hdmSq
    have hf₄ : Integrable f₄ μ := (hCrossAInt k).const_mul 2
    have hf₅ : Integrable f₅ μ := hdaSq
    let s₂ : Ω → ℝ := fun ω => f₁ ω + f₂ ω
    let s₃ : Ω → ℝ := fun ω => s₂ ω + f₃ ω
    let s₄ : Ω → ℝ := fun ω => s₃ ω + f₄ ω
    have hs₂ : Integrable s₂ μ := hf₁.add hf₂
    have hs₃ : Integrable s₃ μ := hs₂.add hf₃
    have hs₄ : Integrable s₄ μ := hs₃.add hf₄
    rw [hlin]
    change ∫ ω, s₄ ω + f₅ ω ∂μ = _
    rw [integral_add hs₄ hf₅]
    change (∫ ω, s₃ ω + f₄ ω ∂μ) + ∫ ω, f₅ ω ∂μ = _
    rw [integral_add hs₃ hf₄]
    change (∫ ω, s₂ ω + f₃ ω ∂μ) +
      ∫ ω, f₄ ω ∂μ + ∫ ω, f₅ ω ∂μ = _
    rw [integral_add hs₂ hf₃]
    change (∫ ω, f₁ ω + f₂ ω ∂μ) +
      ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ + ∫ ω, f₅ ω ∂μ = _
    rw [integral_add hf₁ hf₂]
    simp only [integral_const_mul, f₁, f₂, f₃, f₄, f₅]
    rw [hCrossYZero k, hCrossAZero k]
    ring_nf
  have hStepLe (k : ℕ) :
      ∫ ω, (dM k ω) ^ 2 ∂μ ≤
        ∫ ω, (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2 ∂μ := by
    rw [hStepIdentity k]
    linarith [hYdANonneg k, hdASqNonneg k]
  have hTel (ω : Ω) :
      (Y n ω) ^ 2 - (Y 0 ω) ^ 2 =
        ∑ k ∈ Finset.range n,
          ((Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2) := by
      simpa [sub_eq_add_neg, Finset.sum_sub_distrib] using
        (Finset.sum_range_sub (fun k => (Y k ω) ^ 2) n).symm
  have hIntTel :
      ∫ ω, (Y n ω) ^ 2 - (Y 0 ω) ^ 2 ∂μ =
        ∑ k ∈ Finset.range n,
          ∫ ω, (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2 ∂μ := by
    calc
      _ = ∫ ω, ∑ k ∈ Finset.range n,
            ((Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hTel
      _ = _ := by
          rw [integral_finsetSum (s := Finset.range n)
            (f := fun k ω => (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2)
            (fun k hk => (hYL2 (k + 1)).integrable_sq.sub
              (hYL2 k).integrable_sq)]
  have hEnergy := Finset.sum_le_sum (s := Finset.range n) (fun k hk => hStepLe k)
  have hTerminal : ∫ ω, (Y n ω) ^ 2 ∂μ ≤ 1 := by
    calc
      ∫ ω, (Y n ω) ^ 2 ∂μ ≤ ∫ ω, (1 : ℝ) ∂μ := by
        apply integral_mono_ae
        · exact (hYL2 n).integrable_sq
        · exact integrable_const 1
        · filter_upwards [hYNonneg n, hYLeOne n] with ω hy hle
          have hprod : 0 ≤ Y n ω * (1 - Y n ω) :=
            mul_nonneg hy (sub_nonneg.mpr hle)
          nlinarith
      _ = 1 := by simp
  have hInitial : 0 ≤ ∫ ω, (Y 0 ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg (Y 0 ω)
  calc
    ∫ ω, ∑ k ∈ Finset.range n, stoppedEnergyIncrement M k ω ∂μ =
        ∑ k ∈ Finset.range n, ∫ ω, (dM k ω) ^ 2 ∂μ := by
          change ∫ ω, ∑ k ∈ Finset.range n,
            (M (k + 1) ω - M k ω) ^ 2 ∂μ = _
          rw [integral_finsetSum (s := Finset.range n)
            (f := fun k ω => (M (k + 1) ω - M k ω) ^ 2)
            (fun k hk => (hdM2 k).integrable_sq)]
    _ ≤ ∑ k ∈ Finset.range n,
          ∫ ω, (Y (k + 1) ω) ^ 2 - (Y k ω) ^ 2 ∂μ := hEnergy
    _ = ∫ ω, (Y n ω) ^ 2 - (Y 0 ω) ^ 2 ∂μ := hIntTel.symm
    _ = (∫ ω, (Y n ω) ^ 2 ∂μ) - (∫ ω, (Y 0 ω) ^ 2 ∂μ) := by
          rw [integral_sub ((hYL2 n).integrable_sq) ((hYL2 0).integrable_sq)]
    _ ≤ 1 := by linarith

end ProSto.Martingales
