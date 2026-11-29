import ProSto.Gaussian.SourceGaussianARMarginalLaw
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Isolated candidate for the genuine subcritical geometric innovation series.
This file is deliberately not imported by the project umbrella. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian


def sourceGaussianARSeriesTerm (d : ℕ) (θ : ℝ) (n : ℕ)
    (ω : SourceGaussianARPath d) : SourceGaussianARState d :=
  θ ^ n • sourceGaussianARInnovation d n ω

def sourceGaussianARSeriesPartial (d : ℕ) (θ : ℝ) (n : ℕ)
    (ω : SourceGaussianARPath d) : SourceGaussianARState d :=
  ∑ k ∈ Finset.range n, sourceGaussianARSeriesTerm d θ k ω

def sourceGaussianARInnovationLp (d : ℕ) (n : ℕ) :
    Lp (SourceGaussianARState d) 2 (sourceGaussianARLaw d) :=
  (sourceGaussianARInnovation_hasGaussianLaw d n).memLp_two.toLp
    (sourceGaussianARInnovation d n)

def sourceGaussianARSeriesTermLp (d : ℕ) (θ : ℝ) (n : ℕ) :
    Lp (SourceGaussianARState d) 2 (sourceGaussianARLaw d) :=
  θ ^ n • sourceGaussianARInnovationLp d n

theorem sourceGaussianARSeriesTermLp_norm_bound (d : ℕ) (θ : ℝ) (n : ℕ) :
    ‖sourceGaussianARSeriesTermLp d θ n‖ ≤
      |θ| ^ n * ‖sourceGaussianARInnovationLp d n‖ := by
  rw [sourceGaussianARSeriesTermLp]
  calc
    ‖θ ^ n • sourceGaussianARInnovationLp d n‖ ≤
        ‖θ ^ n‖ * ‖sourceGaussianARInnovationLp d n‖ := norm_smul_le _ _
    _ = |θ| ^ n * ‖sourceGaussianARInnovationLp d n‖ := by
      rw [Real.norm_eq_abs, abs_pow]

theorem sourceGaussianARInnovationLp_norm_eq (d : ℕ) (n : ℕ) :
    ‖sourceGaussianARInnovationLp d n‖ =
      ‖sourceGaussianARInnovationLp d 0‖ := by
  rw [sourceGaussianARInnovationLp, sourceGaussianARInnovationLp,
    Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact HasLaw.identDistrib (sourceGaussianARInnovation_law d n)
    (sourceGaussianARInnovation_law d 0) |>.eLpNorm_eq 2

theorem sourceGaussianARSeriesTermLp_norm_summable (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    Summable (fun n => ‖sourceGaussianARSeriesTermLp d θ n‖) := by
  let C := ‖sourceGaussianARInnovationLp d 0‖
  have hθ' : ‖θ‖ < 1 := by simpa [Real.norm_eq_abs] using hθ
  have hgeo : Summable (fun n : ℕ => ‖θ‖ ^ n) := by
    simpa [Real.norm_eq_abs, abs_pow] using
      (hasSum_geometric_of_norm_lt_one hθ').summable
  have hbound : Summable (fun n : ℕ => ‖θ‖ ^ n * C) := hgeo.mul_right C
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  · intro n
    calc
      ‖sourceGaussianARSeriesTermLp d θ n‖ ≤
          |θ| ^ n * ‖sourceGaussianARInnovationLp d n‖ :=
        sourceGaussianARSeriesTermLp_norm_bound d θ n
      _ = ‖θ‖ ^ n * C := by
        rw [sourceGaussianARInnovationLp_norm_eq]
        rw [← Real.norm_eq_abs θ]
  · exact hbound

theorem sourceGaussianARSeriesTermLp_enorm_tsum_ne_top (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    (∑' n, ‖sourceGaussianARSeriesTermLp d θ n‖ₑ) ≠ ∞ := by
  change (∑' n, (‖sourceGaussianARSeriesTermLp d θ n‖₊ : ℝ≥0∞)) ≠ ∞
  rw [ENNReal.tsum_coe_ne_top_iff_summable_coe]
  exact sourceGaussianARSeriesTermLp_norm_summable d θ hθ

def sourceGaussianARGeometricSeries (d : ℕ) (θ : ℝ)
    (ω : SourceGaussianARPath d) : SourceGaussianARState d :=
  (∑' n, sourceGaussianARSeriesTermLp d θ n) ω

theorem sourceGaussianARGeometricSeries_hasSum_ae (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    ∀ᵐ ω ∂sourceGaussianARLaw d,
      HasSum (fun n => sourceGaussianARSeriesTerm d θ n ω)
        (sourceGaussianARGeometricSeries d θ ω) := by
  let f : ℕ → Lp (SourceGaussianARState d) 2 (sourceGaussianARLaw d) :=
    sourceGaussianARSeriesTermLp d θ
  have hsum : (∑' n, ‖f n‖ₑ) ≠ ∞ :=
    sourceGaussianARSeriesTermLp_enorm_tsum_ne_top d θ hθ
  have hLp := Lp.hasSum_coeFn_tsum hsum
  have hterm (n : ℕ) :
      (fun ω => f n ω) =ᵐ[sourceGaussianARLaw d]
        sourceGaussianARSeriesTerm d θ n := by
    filter_upwards [Lp.coeFn_smul (θ ^ n) (sourceGaussianARInnovationLp d n),
      (sourceGaussianARInnovation_hasGaussianLaw d n).memLp_two.coeFn_toLp] with ω hsmul hinnov
    calc
      f n ω = θ ^ n • sourceGaussianARInnovationLp d n ω := hsmul
      _ = θ ^ n • sourceGaussianARInnovation d n ω := by
        exact congrArg (fun x => θ ^ n • x) hinnov
      _ = sourceGaussianARSeriesTerm d θ n ω := rfl
  have hterm_all : ∀ᵐ ω ∂sourceGaussianARLaw d, ∀ n,
      (fun ω => f n ω) ω = sourceGaussianARSeriesTerm d θ n ω :=
    ae_all_iff.2 hterm
  filter_upwards [hLp, hterm_all] with ω hω hω'
  exact hω.congr_fun (fun n => (hω' n).symm)

theorem sourceGaussianARGeometricSeries_eq_tsum_ae (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    (fun ω => sourceGaussianARGeometricSeries d θ ω) =ᵐ[sourceGaussianARLaw d]
      fun ω => ∑' n, sourceGaussianARSeriesTerm d θ n ω := by
  filter_upwards [sourceGaussianARGeometricSeries_hasSum_ae d θ hθ] with ω hω
  exact hω.tsum_eq.symm

theorem sourceGaussianARGeometricSeries_aemeasurable (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) : AEMeasurable (sourceGaussianARGeometricSeries d θ)
      (sourceGaussianARLaw d) := by
  exact (Lp.aestronglyMeasurable (∑' n, sourceGaussianARSeriesTermLp d θ n)).aemeasurable

theorem sourceGaussianARSeriesPartial_tendsto_ae (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    ∀ᵐ ω ∂sourceGaussianARLaw d,
      Tendsto (fun n => sourceGaussianARSeriesPartial d θ n ω) atTop
        (𝓝 (sourceGaussianARGeometricSeries d θ ω)) := by
  filter_upwards [sourceGaussianARGeometricSeries_hasSum_ae d θ hθ] with ω hω
  have ht := hω.tendsto_sum_nat
  simpa [sourceGaussianARSeriesPartial] using ht

theorem sourceGaussianARSeriesPartial_measurable (d : ℕ) (θ : ℝ) (n : ℕ) :
    Measurable (sourceGaussianARSeriesPartial d θ n) := by
  unfold sourceGaussianARSeriesPartial
  apply Finset.measurable_sum
  intro k hk
  unfold sourceGaussianARSeriesTerm
  exact (sourceGaussianARInnovation_measurable d k).const_smul (θ ^ k)

theorem sourceGaussianARSeriesTerm_charFunDual (d : ℕ) (θ : ℝ) (n : ℕ)
    (L : StrongDual ℝ (SourceGaussianARState d)) :
    charFunDual ((sourceGaussianARLaw d).map
      (sourceGaussianARSeriesTerm d θ n)) L =
        Complex.exp (-((θ ^ (2 * n)) * ‖L‖ ^ 2) / 2) := by
  let E := SourceGaussianARState d
  let X := sourceGaussianARInnovation d n
  let c := θ ^ n
  have hscale : (fun ω => c • X ω) =
      (c • ContinuousLinearMap.id ℝ E) ∘ X := by
    funext ω
    simp
  have hmap : (sourceGaussianARLaw d).map (fun ω => c • X ω) =
      ((sourceGaussianARLaw d).map X).map (c • ContinuousLinearMap.id ℝ E) := by
    rw [hscale, Measure.map_map (by fun_prop) (sourceGaussianARInnovation_measurable d n)]
  rw [show sourceGaussianARSeriesTerm d θ n = fun ω => c • X ω by
    funext ω
    rfl, hmap, (sourceGaussianARInnovation_law d n).map_eq, charFunDual_map]
  rw [charFunDual_stdGaussian]
  have hcomp : L.comp (c • ContinuousLinearMap.id ℝ E) = c • L := by
    ext x
    simp [smul_eq_mul]
  rw [hcomp, norm_smul, Real.norm_eq_abs]
  have habs : (|θ| ^ n) ^ 2 = θ ^ (2 * n) := by
    have hsq : (|θ| ^ n) ^ 2 = (θ ^ n) ^ 2 := by
      rw [← abs_pow, sq_abs]
    rw [hsq, show 2 * n = n * 2 by omega, pow_mul]
  have hnorm : |c| ^ 2 = θ ^ (2 * n) := by
    dsimp [c]
    rw [abs_pow]
    exact habs
  have hnormC : (↑|c| : ℂ) ^ 2 = (↑θ : ℂ) ^ (2 * n) := by
    exact_mod_cast hnorm
  push_cast
  rw [mul_pow, hnormC]

theorem sourceGaussianARSeriesPartial_charFunDual (d : ℕ) (θ : ℝ) (n : ℕ)
    (L : StrongDual ℝ (SourceGaussianARState d)) :
    charFunDual ((sourceGaussianARLaw d).map (sourceGaussianARSeriesPartial d θ n)) L =
      Complex.exp (-(sourceGaussianARVarianceSum θ n) * ‖L‖ ^ 2 / 2) := by
  let X : ℕ → SourceGaussianARPath d → SourceGaussianARState d :=
    fun k ω => sourceGaussianARSeriesTerm d θ k ω
  have hX : iIndepFun X (sourceGaussianARLaw d) := by
    exact (sourceGaussianARInnovations_iid d).comp
      (fun k z => θ ^ k • z) (fun _ => by fun_prop)
  have hprod := (hX.restrict (Finset.range n)).charFunDual_map_fun_finsetSum_eq_prod
    (s := Finset.range n) (fun k hk =>
      (sourceGaussianARInnovation_measurable d k).const_smul (θ ^ k) |>.aemeasurable)
  rw [show sourceGaussianARSeriesPartial d θ n = fun ω => ∑ k ∈ Finset.range n, X k ω by
    funext ω
    simp [X, sourceGaussianARSeriesPartial]]
  have hprodL := congrFun hprod L
  have hfun : (fun ω => ∑ k ∈ Finset.range n,
      θ ^ k • sourceGaussianARInnovation d k ω) =
      (fun ω => ∑ i ∈ Finset.range n,
        (θ ^ i • sourceGaussianARInnovation d i) ω) := by
    funext ω
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  change charFunDual ((sourceGaussianARLaw d).map
      (fun ω => ∑ k ∈ Finset.range n,
        θ ^ k • sourceGaussianARInnovation d k ω)) L = _
  rw [hfun, hprodL]
  rw [Finset.prod_apply]
  have htermChar (k : ℕ) :
      charFunDual ((sourceGaussianARLaw d).map
        (θ ^ k • sourceGaussianARInnovation d k)) L =
        Complex.exp (-((θ ^ (2 * k)) * ‖L‖ ^ 2) / 2) := by
    convert sourceGaussianARSeriesTerm_charFunDual d θ k L using 1 <;>
      congr 1 <;> funext ω <;> rfl
  simp_rw [htermChar]
  rw [← Complex.exp_sum]
  unfold sourceGaussianARVarianceSum
  have hreal :
      (∑ k ∈ Finset.range n, -(θ ^ (2 * k) * ‖L‖ ^ 2) / 2) =
        -(∑ k ∈ Finset.range n, θ ^ (2 * k)) * ‖L‖ ^ 2 / 2 := by
    calc
      (∑ k ∈ Finset.range n, -(θ ^ (2 * k) * ‖L‖ ^ 2) / 2) =
          ∑ k ∈ Finset.range n, θ ^ (2 * k) * (-‖L‖ ^ 2 / 2) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = (∑ k ∈ Finset.range n, θ ^ (2 * k)) * (-‖L‖ ^ 2 / 2) :=
        (Finset.sum_mul _ _ _).symm
      _ = -(∑ k ∈ Finset.range n, θ ^ (2 * k)) * ‖L‖ ^ 2 / 2 := by ring
  congr 1
  exact_mod_cast hreal

theorem sourceGaussianARGeometricSeries_law (d : ℕ) (θ : ℝ)
    (hθ : |θ| < 1) :
    (sourceGaussianARLaw d).map (sourceGaussianARGeometricSeries d θ) =
      sourceGaussianARAffineLaw 0 (1 / (1 - θ ^ 2)) := by
  let P := sourceGaussianARLaw d
  let S := sourceGaussianARGeometricSeries d θ
  have hdist : TendstoInDistribution (sourceGaussianARSeriesPartial d θ)
      atTop S (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun n => (sourceGaussianARSeriesPartial_measurable d θ n).aemeasurable)
      (sourceGaussianARGeometricSeries_aemeasurable d θ hθ)
      (sourceGaussianARSeriesPartial_tendsto_ae d θ hθ)
  apply Measure.ext_of_charFunDual
  ext L
  let t : SourceGaussianARState d := (InnerProductSpace.toDual ℝ _).symm L
  have hchar := hdist.tendsto_charFun t
  have hfinite (n : ℕ) :
      charFun (P.map (sourceGaussianARSeriesPartial d θ n)) t =
        Complex.exp (-sourceGaussianARVarianceSum θ n * ‖L‖ ^ 2 / 2) := by
    rw [charFun_toDual_symm_eq_charFunDual L]
    simpa [P, t] using sourceGaussianARSeriesPartial_charFunDual d θ n L
  have hv := sourceGaussianARVarianceSum_subcritical_tendsto θ hθ
  have harg : Tendsto (fun n : ℕ => -sourceGaussianARVarianceSum θ n * ‖L‖ ^ 2 / 2)
      atTop (𝓝 (-(1 / (1 - θ ^ 2)) * ‖L‖ ^ 2 / 2)) := by
    have hscale := hv.neg.mul_const (‖L‖ ^ 2 / 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscale
  have hargC := Complex.continuous_ofReal.continuousAt.tendsto.comp harg
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hargC
  have hlim := hchar.congr hfinite
  have hexp' : Tendsto
      (fun n => Complex.exp (-sourceGaussianARVarianceSum θ n * ‖L‖ ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (-(1 / (1 - θ ^ 2)) * ‖L‖ ^ 2 / 2))) := by
    simpa [Function.comp_def] using hexp
  have hcf : charFun (P.map S) t =
      Complex.exp (-(1 / (1 - θ ^ 2)) * ‖L‖ ^ 2 / 2) :=
    tendsto_nhds_unique hlim hexp'
  have hcfDual : charFunDual (P.map S) L =
      Complex.exp (-(1 / (1 - θ ^ 2)) * ‖L‖ ^ 2 / 2) := by
    rw [← charFun_toDual_symm_eq_charFunDual L]
    exact hcf
  have hθsq : θ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one θ).mpr hθ
  have hden : 0 < 1 - θ ^ 2 := sub_pos.mpr hθsq
  calc
    charFunDual (P.map S) L =
        Complex.exp (-(1 / (1 - θ ^ 2)) * ‖L‖ ^ 2 / 2) := hcfDual
    _ = charFunDual (sourceGaussianARAffineLaw 0 (1 / (1 - θ ^ 2))) L := by
      rw [sourceGaussianARAffineLaw_charFunDual 0 _ (by positivity) L]
      simp
      ring_nf

end ProSto.Gaussian
