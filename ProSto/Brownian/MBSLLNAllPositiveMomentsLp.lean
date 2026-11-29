import ProSto.Brownian.MBSLLNAllPositiveMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The `Lᵖ` and probability consequences in `MBSLLN`

Source: `ch-brownien.tex:856–859`.  This module follows the moment computation
in `MBSLLNAllPositiveMoments`: it identifies the resulting `Lᵖ` seminorm,
then uses the Chebyshev–Markov estimate to pass to convergence in probability.
It does not include the later Doob/Borel–Cantelli argument.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The ratio `B_t/t` belongs to `Lᵖ` for every finite positive exponent.
This makes the seminorm formula below a genuine `Lᵖ` statement. -/
theorem brownian_ratio_memLp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : t ≠ 0) (p : ℝ) (hp : 0 < p) :
    MemLp (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P := by
  let hPre := hB.toIsPreBrownianReal
  letI : IsProbabilityMeasure P := hPre.isGaussianProcess.isProbabilityMeasure
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  have hLaw : HasLaw (B t) (gaussianReal 0 t) P := hPre.hasLaw_eval t
  have hpq : ENNReal.ofReal p ≠ ∞ := by simp
  have hId : MemLp id (ENNReal.ofReal p) (gaussianReal 0 t) :=
    memLp_id_gaussianReal' (μ := 0) (v := t) (ENNReal.ofReal p) hpq
  have hBt : MemLp (B t) (ENNReal.ofReal p) P := hLaw.memLp hId
  have hscaled := hBt.const_mul ((t : ℝ)⁻¹)
  have hEq : (fun ω => B t ω / (t : ℝ)) = fun ω => (t : ℝ)⁻¹ * B t ω := by
    funext ω
    rw [div_eq_mul_inv, mul_comm]
  rw [hEq]
  exact hscaled

/-- The `Lᵖ` seminorm of `B_t/t` is the `p`th root of the moment computed
from the scaling `B_t ≍ √t B₁`. -/
theorem brownian_ratio_lpNorm_eq_moment_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : t ≠ 0) (p : ℝ) (hp : 0 < p) :
    lpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P =
      (standardGaussianAbsMoment p / (t : ℝ) ^ (p / 2)) ^ (1 / p) := by
  have hmem := brownian_ratio_memLp hB t ht p hp
  have hmeas := hmem.aestronglyMeasurable
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hmeas]
  have hq : (ENNReal.ofReal p).toReal = p := by simp [hp.le]
  rw [hq]
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  have hI : (∫ ω, ‖B t ω / (t : ℝ)‖ ^ p ∂P) =
      ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
  have hmom := brownian_ratio_rpow_moment hB t ht p hp
  rw [hI, hmom]
  congr 2
  ring

/-- The `Lᵖ` seminorm of `B_t/t` tends to zero, for every `p>0`. -/
theorem brownian_ratio_lpNorm_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (p : ℝ) (hp : 0 < p) :
    Filter.Tendsto
      (fun t : ℝ≥0 => lpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P)
      Filter.atTop (𝓝 0) := by
  have hmom := brownian_ratio_rpow_moment_tendsto_zero hB p hp
  have hroot := Real.continuousAt_rpow_const (0 : ℝ) (1 / p)
    (Or.inr (by positivity : 0 ≤ 1 / p))
  have h := hroot.tendsto.comp hmom
  have hzero : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
  rw [hzero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ≥0)] with t ht
  change (∫ ω, |B t ω / (t : ℝ)| ^ p ∂P) ^ (1 / p) = _
  rw [brownian_ratio_rpow_moment hB t ht p hp]
  exact (brownian_ratio_lpNorm_eq_moment_rpow hB t ht p hp).symm

/-- The source's next consequence: the ratios converge to zero in measure.
We use `eLpNorm → convergence in measure`, with the `Lᵖ` seminorm limit above
and the finite-time restriction `t ≠ 0` handled by eventuality at infinity. -/
theorem brownian_ratio_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (p : ℝ) (hp : 0 < p) :
    TendstoInMeasure P
      (fun t : ℝ≥0 => fun ω => B t ω / (t : ℝ))
      (Filter.atTop : Filter ℝ≥0) (fun _ : Ω => (0 : ℝ)) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by
    have hpos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp
    exact hpos.ne'
  have hlp := brownian_ratio_lpNorm_tendsto_zero hB p hp
  have hcast := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlp
  have hcast0 : Filter.Tendsto
      (fun t : ℝ≥0 => ENNReal.ofReal (lpNorm (fun ω => B t ω / (t : ℝ))
        (ENNReal.ofReal p) P)) (Filter.atTop : Filter ℝ≥0) (𝓝 (ENNReal.ofReal 0)) := by
    change Filter.Tendsto (ENNReal.ofReal ∘ fun t : ℝ≥0 =>
      lpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P)
      (Filter.atTop : Filter ℝ≥0) (𝓝 (ENNReal.ofReal 0))
    exact hcast
  have hcast0' : Filter.Tendsto
      (fun t : ℝ≥0 => ENNReal.ofReal (lpNorm (fun ω => B t ω / (t : ℝ))
        (ENNReal.ofReal p) P)) (Filter.atTop : Filter ℝ≥0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using hcast0
  have heLp' : Filter.Tendsto
      (fun t => eLpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P)
      (Filter.atTop : Filter ℝ≥0) (𝓝 0) := by
    have hEq : Filter.EventuallyEq (α := ℝ≥0) (Filter.atTop : Filter ℝ≥0)
      (fun t : ℝ≥0 => ENNReal.ofReal (lpNorm (fun ω => B t ω / (t : ℝ))
          (ENNReal.ofReal p) P))
        (fun t => eLpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P) := by
      change ∀ᶠ t : ℝ≥0 in (Filter.atTop : Filter ℝ≥0), _
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ≥0)] with t ht
      have hm := brownian_ratio_memLp hB t ht p hp
      exact MeasureTheory.ofReal_lpNorm hm
    exact Filter.Tendsto.congr' (l₁ := (Filter.atTop : Filter ℝ≥0))
      (f₁ := fun t : ℝ≥0 =>
      ENNReal.ofReal (lpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P))
      (f₂ := fun t : ℝ≥0 => eLpNorm (fun ω => B t ω / (t : ℝ)) (ENNReal.ofReal p) P)
      hEq hcast0'
  have heLp : Filter.Tendsto (fun t => eLpNorm (fun ω => B t ω / (t : ℝ)) q P)
      (Filter.atTop : Filter ℝ≥0) (𝓝 0) := by simpa [q] using heLp'
  exact MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (μ := P)
    (p := q) (f := fun t ω => B t ω / (t : ℝ)) (g := fun _ : Ω => (0 : ℝ)) hq0 (by
      change Filter.Tendsto (fun n : ℝ≥0 => eLpNorm
        ((fun ω => B n ω / (n : ℝ)) - (fun _ : Ω => (0 : ℝ))) q P)
        (Filter.atTop : Filter ℝ≥0) (𝓝 0)
      convert heLp using 1
      ext t
      congr 1
      funext ω
      simp)

end ProSto.Brownian
