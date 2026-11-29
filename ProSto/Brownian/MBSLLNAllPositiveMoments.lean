import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProSto.Brownian.GaussianScaledLaw

/-!
# The positive-order moment calculation in the Brownian long-time law

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 856–859. The course uses
`B_t ≍ √t B₁` and writes, for each `p>0`,
`E(|B_t/t|^p)=c_p/t^(p/2)`, where `c_p=E(|B₁|^p)`. This module formalizes
that scaling identity and the resulting limit of these moments. The later
Doob/Borel–Cantelli argument proving almost-sure convergence is separate.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The standard Gaussian absolute moment used as `c_p` in the source proof. -/
noncomputable def standardGaussianAbsMoment (p : ℝ) : ℝ :=
  ∫ x, |x| ^ p ∂gaussianReal 0 1

/-- Every positive-order absolute moment used above is genuinely integrable
under the standard Gaussian; thus `c_p` is a finite moment, not the zero
convention for a nonintegrable Bochner integrand. -/
theorem standardGaussianAbsMoment_integrable (p : ℝ) (hp : 0 < p) :
    Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by
    simp [q, ENNReal.ofReal_eq_zero, not_le.mpr hp]
  have hqtop : q ≠ ∞ := by simp [q]
  have hmem : MemLp id q (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) q hqtop
  have hint := hmem.integrable_norm_rpow hq0 hqtop
  have hqreal : q.toReal = p := by simp [q, hp.le]
  simpa [Real.norm_eq_abs, hqreal] using hint

private theorem measurable_abs_rpow (p : ℝ) (hp : 0 ≤ p) (c : ℝ) :
    Measurable (fun x : ℝ => |x / c| ^ p) := by
  have hbase : Measurable (fun x : ℝ => ‖x / c‖₊) :=
    measurable_nnnorm.comp (measurable_id.div_const c)
  have hrpow : Measurable (fun x : ℝ => ‖x / c‖₊ ^ p) :=
    (NNReal.continuous_rpow_const hp).measurable.comp hbase
  have hcast : Measurable (fun x : ℝ => ((‖x / c‖₊ ^ p : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp hrpow
  have hEq : (fun x : ℝ => |x / c| ^ p) =
      fun x => ((‖x / c‖₊ ^ p : ℝ≥0) : ℝ) := by
    funext x
    rw [NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs, abs_div]
  rw [hEq]
  exact hcast

private theorem sqrt_ratio_rpow
    (t p : ℝ) (ht : 0 < t) :
    (Real.sqrt t / t) ^ p = t ^ (-p / 2) := by
  calc
    (Real.sqrt t / t) ^ p = (Real.sqrt t) ^ p / t ^ p :=
      Real.div_rpow (Real.sqrt_nonneg t) ht.le p
    _ = t ^ ((1 / 2 : ℝ) * p) / t ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    _ = t ^ ((1 / 2 : ℝ) * p - p) := (Real.rpow_sub ht _ _).symm
    _ = t ^ (-p / 2) := by congr 1 <;> ring

/-- For every positive real order `p`, the Gaussian scaling calculation in
the proof of `MBSLLN` gives
`E(|B_t/t|^p) = c_p / t^(p/2)`. The proof compares the laws of `B_t` and
`√t B₁` and then pulls the positive scalar factor through the absolute
`p`-moment, in the order used in `ch-brownien.tex:856–859`. -/
theorem brownian_ratio_rpow_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : t ≠ 0) (p : ℝ) (hp : 0 < p) :
    ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P =
      standardGaussianAbsMoment p / (t : ℝ) ^ (p / 2) := by
  let hPre := hB.toIsPreBrownianReal
  letI : IsProbabilityMeasure P := hPre.isGaussianProcess.isProbabilityMeasure
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  have hLaw : HasLaw (B t) (gaussianReal 0 t) P := hPre.hasLaw_eval t
  have hOneLaw : HasLaw (B 1) (gaussianReal 0 1) P := hPre.hasLaw_eval 1
  have hCpIntegrable := standardGaussianAbsMoment_integrable p hp
  have hOneMomentIntegrable : Integrable (fun ω => |B 1 ω| ^ p) P :=
    hOneLaw.integrable_comp hCpIntegrable
  have hScaledLaw : HasLaw (fun ω => Real.sqrt (t : ℝ) * B 1 ω)
      (gaussianReal 0 t) P := by
    simpa using
      sqrt_mul_standard_gaussian_hasLaw P (B 1) hOneLaw (t : ℝ) (by positivity)
  let c : ℝ := Real.sqrt (t : ℝ) / (t : ℝ)
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hcpow : c ^ p = (t : ℝ) ^ (-p / 2) :=
    sqrt_ratio_rpow (t : ℝ) p htpos
  have hCompare :
      ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P =
        ∫ ω, |Real.sqrt (t : ℝ) * B 1 ω / (t : ℝ)| ^ p ∂P := by
    calc
      ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P =
          ∫ x, |x / (t : ℝ)| ^ p ∂gaussianReal 0 t :=
        hLaw.integral_comp
          (f := fun x : ℝ => |x / (t : ℝ)| ^ p)
          (measurable_abs_rpow p (le_of_lt hp) (t : ℝ)).aestronglyMeasurable
      _ = ∫ ω, |Real.sqrt (t : ℝ) * B 1 ω / (t : ℝ)| ^ p ∂P :=
        (hScaledLaw.integral_comp
          (f := fun x : ℝ => |x / (t : ℝ)| ^ p)
          (measurable_abs_rpow p (le_of_lt hp) (t : ℝ)).aestronglyMeasurable).symm
  have hFactor : ∀ x : ℝ,
      |Real.sqrt (t : ℝ) * x / (t : ℝ)| ^ p = c ^ p * |x| ^ p := by
    intro x
    rw [show Real.sqrt (t : ℝ) * x / (t : ℝ) = c * x by
      dsimp [c]
      ring]
    rw [abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg x)]
  have hOneMoment :
      ∫ ω, |B 1 ω| ^ p ∂P = standardGaussianAbsMoment p := by
    simpa [standardGaussianAbsMoment] using
      hOneLaw.integral_comp (f := fun x : ℝ => |x / (1 : ℝ)| ^ p)
      (measurable_abs_rpow p (le_of_lt hp) 1).aestronglyMeasurable
  calc
    ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P =
        c ^ p * ∫ ω, |B 1 ω| ^ p ∂P := by
      rw [hCompare]
      calc
        ∫ ω, |Real.sqrt (t : ℝ) * B 1 ω / (t : ℝ)| ^ p ∂P =
            ∫ ω, c ^ p * |B 1 ω| ^ p ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          exact hFactor (B 1 ω)
        _ = c ^ p * ∫ ω, |B 1 ω| ^ p ∂P := integral_const_mul _ _
    _ = standardGaussianAbsMoment p / (t : ℝ) ^ (p / 2) := by
      rw [hOneMoment, hcpow, div_eq_mul_inv]
      have hexp : -p * (2 : ℝ)⁻¹ = -(p / 2) := by ring
      rw [hexp, Real.rpow_neg (le_of_lt htpos)]
      ring

/-- The positive-order moments in the preceding identity tend to zero as
`t → ∞`, the first consequence drawn in the source proof of `MBSLLN`. -/
theorem brownian_ratio_rpow_moment_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (p : ℝ) (hp : 0 < p) :
    Filter.Tendsto
      (fun t : ℝ≥0 => ∫ ω, |B t ω / (t : ℝ)| ^ p ∂P)
      Filter.atTop (𝓝 0) := by
  let cp := standardGaussianAbsMoment p
  have ht : Filter.Tendsto (fun t : ℝ≥0 => (t : ℝ)) Filter.atTop Filter.atTop :=
    NNReal.tendsto_coe_atTop.2 Filter.tendsto_id
  have hpow : Filter.Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (p / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p / 2)).comp ht
  have hlimit : Filter.Tendsto (fun t : ℝ≥0 => cp / (t : ℝ) ^ (p / 2))
      Filter.atTop (𝓝 0) := hpow.const_div_atTop cp
  refine hlimit.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ≥0)] with t ht0
  exact (brownian_ratio_rpow_moment hB t ht0 p hp).symm

end ProSto.Brownian
