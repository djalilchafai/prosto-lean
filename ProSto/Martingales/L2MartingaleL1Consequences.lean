import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Probability.Martingale.Basic
import ProSto.Martingales.L2MartingaleAlmostSureLimit

/-!
# L¹ consequences of the martingale's L² convergence

Source: `ch-martingales.tex`, theorem `martborL2`, immediately after the
L² convergence assertion. On a probability space the inclusion `L² → L¹` is
continuous; the integral is then continuous on `L¹`, giving convergence of
expectations.
-/

open Filter MeasureTheory
open scoped MeasureTheory Topology ENNReal

namespace ProSto.Martingales

/-- The natural inclusion from `L²` to `L¹` on a probability space. -/
noncomputable def l2ToL1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := by
  let emb : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ := {
    toFun := fun (f : Lp ℝ 2 μ) =>
      ⟨(↑f : Ω →ₘ[μ] ℝ),
        Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) f.2⟩
    map_add' := by
      intro f g
      apply Lp.ext
      rfl
    map_smul' := by
      intro c f
      apply Lp.ext
      rfl
  }
  exact emb.mkContinuous 1 (by
    intro f
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- The inclusion does not alter the underlying almost-everywhere function. -/
theorem l2ToL1_coeFn_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    (l2ToL1 f : Ω → ℝ) =ᵐ[μ] (f : Ω → ℝ) := by
  rfl

/-- L² convergence of a sequence implies L¹ convergence on a probability
space via the continuous inclusion, without changing representatives. -/
theorem tendsto_l1_of_tendsto_l2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → Lp ℝ 2 μ) (Flim : Lp ℝ 2 μ)
    (hF : Tendsto F atTop (𝓝 Flim)) :
    Tendsto (fun n => l2ToL1 (F n)) atTop (𝓝 (l2ToL1 Flim)) :=
  (l2ToL1.continuous.tendsto Flim).comp hF

/-- Convergence of the martingale in `L²` gives convergence in `L¹`, and
therefore convergence of its expectations to the expectation of the `L²`
limit representative. -/
theorem tendsto_integral_of_tendsto_l2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : ∀ n, MemLp (M n) 2 μ)
    (Mlim : Lp ℝ 2 μ)
    (hconv : Tendsto (martingaleL2Class M hM) atTop (𝓝 Mlim)) :
    Tendsto (fun n => ∫ ω, M n ω ∂μ) atTop
      (𝓝 (∫ ω, (Mlim : Ω → ℝ) ω ∂μ)) := by
  let F : ℕ → Lp ℝ 1 μ := fun n => l2ToL1 (martingaleL2Class M hM n)
  have hL1 := tendsto_l1_of_tendsto_l2 (martingaleL2Class M hM) Mlim hconv
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hInt : Tendsto (fun n => I (F n)) atTop (𝓝 (I (l2ToL1 Mlim))) :=
    (I.continuous.tendsto (l2ToL1 Mlim)).comp (by simpa [F] using hL1)
  have hRep : ∀ n, I (F n) = ∫ ω, M n ω ∂μ := by
    intro n
    calc
      I (F n) = L1.integral (F n) := (L1.integral_eq (F n)).symm
      _ = ∫ ω, (F n : Ω → ℝ) ω ∂μ := L1.integral_eq_integral (F n)
      _ = ∫ ω, M n ω ∂μ := by
        apply integral_congr_ae
        exact (l2ToL1_coeFn_ae (martingaleL2Class M hM n)).trans
          (hM n).coeFn_toLp
  have hLimit : I (l2ToL1 Mlim) =
      ∫ ω, (Mlim : Ω → ℝ) ω ∂μ := by
    calc
      I (l2ToL1 Mlim) = L1.integral (l2ToL1 Mlim) :=
        (L1.integral_eq (l2ToL1 Mlim)).symm
      _ = ∫ ω, (l2ToL1 Mlim : Ω → ℝ) ω ∂μ :=
        L1.integral_eq_integral (l2ToL1 Mlim)
      _ = ∫ ω, (Mlim : Ω → ℝ) ω ∂μ :=
        integral_congr_ae (l2ToL1_coeFn_ae Mlim)
  rw [← hLimit]
  exact Filter.Tendsto.congr hRep hInt

/-- The martingale property keeps every expectation equal to the initial
expectation; combining this with convergence of expectations identifies the
limit's expectation. -/
theorem integral_initial_eq_integral_l2_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (Mlim : Lp ℝ 2 μ)
    (hconv : Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim)) :
    ∫ ω, M 0 ω ∂μ = ∫ ω, (Mlim : Ω → ℝ) ω ∂μ := by
  have hInt := tendsto_integral_of_tendsto_l2 M hL2 Mlim hconv
  have hConst : ∀ n, ∫ ω, M n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
    intro n
    have hset := hM.setIntegral_eq (i := 0) (j := n) (by omega)
      (s := Set.univ) MeasurableSet.univ
    simpa using hset.symm
  have hIntConst : Tendsto (fun n => ∫ ω, M n ω ∂μ) atTop
      (𝓝 (∫ ω, M 0 ω ∂μ)) := by
    convert tendsto_const_nhds using 1
    funext n
    exact hConst n
  exact (tendsto_nhds_unique hInt hIntConst).symm

end ProSto.Martingales
