import ProSto.Brownian.PreBrownianHilbertSeries
import ProSto.Gaussian.GvecSourceGaussianLimit

/-! Source `premb` (1379–1419): apply the source Gaussian L²-closure lemma
to the actual Hilbert series and recover its mean and covariance. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian
open ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Scalar specialization of the accepted source gvec closure, by a one-coordinate isometry. -/
theorem preBrownian_scalar_gaussian_L2_limit (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hG : ∀ n, HasGaussianLaw (F n) P) (hf2 : MemLp f 2 P)
    (hc : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw f P := by
  let L := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hFc (n : ℕ) : eLpNorm ((fun ω => L (F n ω))-(fun ω => L (f ω))) 2 P =
      eLpNorm (F n-f) 2 P := by
    apply eLpNorm_congr_norm_ae
      ((L.continuous.measurable.comp (hF n)).aestronglyMeasurable.sub
        (L.continuous.measurable.comp hf).aestronglyMeasurable)
      ((hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω => by
      change ‖L (F n ω)-L (f ω)‖ = ‖F n ω-f ω‖
      exact (congrArg norm (L.toLinearEquiv.map_sub (F n ω) (f ω))).symm.trans (L.norm_map _)
  have hg := gvec_hasGaussianLaw_limit (fun n ω => L (F n ω)) (fun ω => L (f ω))
    (fun n => L.continuous.measurable.comp (hF n)) (L.continuous.measurable.comp hf)
    (fun n => (hG n).map_equiv_fun L.toContinuousLinearEquiv)
    (hf2.continuousLinearMap_comp L.toContinuousLinearEquiv.toContinuousLinearMap)
    (by simpa only [hFc] using hc)
  have hout := hg.map_equiv_fun L.symm.toContinuousLinearEquiv
  change HasGaussianLaw (fun ω => L.symm (L (f ω))) P at hout
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hout

variable (P) (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (hind : iIndepFun X P)

/-- The measurable representative of the constructed L² random variable. -/
def preBrownianHilbertVariable (f : H) : Ω → ℝ :=
  preBrownianHilbertIsometry P X hX e hind f

def preBrownianHilbertPartial (f : H) (N : ℕ) : Lp ℝ 2 P :=
  ∑ n ∈ Finset.range N, inner ℝ f (e n) • preBrownianNormalLp P X hX n

omit [IsProbabilityMeasure P] in
include hind in
theorem preBrownianHilbertPartial_gaussian (f : H) (N : ℕ) :
    HasGaussianLaw (preBrownianHilbertPartial P X hX e f N) P := by
  let s := Finset.range N
  have hi := (hind.restrict s).comp (fun n x => inner ℝ f (e n) • x)
    (fun n => by fun_prop)
  have hg := hi.hasGaussianLaw_fun_sum (fun (n : s) => (hX n).hasGaussianLaw.fun_smul (inner ℝ f (e n)))
  have he : (fun ω => ∑ n : s, inner ℝ f (e n) • X n ω) =ᵐ[P]
      preBrownianHilbertPartial P X hX e f N := by
    have hh := (Lp.coeFn_fun_finsetSum s
      (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n))
    have hterm : ∀ n : s, (fun ω => inner ℝ f (e n) • X n ω) =ᵐ[P]
        (inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) := by
      intro n
      exact ((Lp.coeFn_smul _ _).trans
        ((preBrownianNormalLp_ae P X hX n).fun_comp (fun x => inner ℝ f (e n) • x))).symm
    have hall := ae_all_iff.mpr hterm
    filter_upwards [hh, hall] with ω hsum hω
    change (∑ n : s, inner ℝ f (e n) • X n ω) =
      (∑ n ∈ s, inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) ω
    calc
      (∑ n : s, inner ℝ f (e n) • X n ω) =
          ∑ n : s, (inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) ω :=
        Finset.sum_congr rfl (fun n _ => hω n)
      _ = ∑ n ∈ s, (inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) ω :=
        Finset.sum_coe_sort s (fun (n : ℕ) =>
          (inner ℝ f (e n) • preBrownianNormalLp P X hX n : Lp ℝ 2 P) ω)
      _ = _ := hsum.symm
  exact hg.congr he

theorem preBrownianHilbertVariable_L2_tendsto (f : H) :
    Tendsto (fun N => eLpNorm ((preBrownianHilbertPartial P X hX e f N : Ω → ℝ)-
      preBrownianHilbertVariable P X hX e hind f) 2 P) atTop (𝓝 0) := by
  simpa only [Lp.edist_def, preBrownianHilbertPartial, preBrownianHilbertVariable] using tendsto_iff_edist_tendsto_0.mp
    (preBrownianHilbertSeries_tendsto P X hX e hind f)

theorem preBrownianHilbertVariable_gaussian (f : H) :
    HasGaussianLaw (preBrownianHilbertVariable P X hX e hind f) P := by
  apply preBrownian_scalar_gaussian_L2_limit
    (fun N => (preBrownianHilbertPartial P X hX e f N : Ω → ℝ))
    (preBrownianHilbertVariable P X hX e hind f)
    (fun N => (Lp.stronglyMeasurable _).measurable) (Lp.stronglyMeasurable _).measurable
    (preBrownianHilbertPartial_gaussian P X hX e hind f)
    (Lp.memLp _) (preBrownianHilbertVariable_L2_tendsto P X hX e hind f)

theorem preBrownianHilbertPartial_integral (f : H) (N : ℕ) :
    P[preBrownianHilbertPartial P X hX e f N] = 0 := by
  unfold preBrownianHilbertPartial
  rw [integral_congr_ae (Lp.coeFn_fun_finsetSum (Finset.range N)
    (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n))]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro n hn
    rw [integral_congr_ae (Lp.coeFn_smul _ _)]
    change (∫ a, inner ℝ f (e n) • preBrownianNormalLp P X hX n a ∂P) = 0
    rw [integral_smul,
      integral_congr_ae (preBrownianNormalLp_ae P X hX n), (hX n).integral_eq,
      integral_id_gaussianReal, smul_zero]
  · intro n hn
    exact (Lp.memLp _).integrable (by norm_num)

theorem preBrownianHilbertVariable_integral (f : H) :
    P[preBrownianHilbertVariable P X hX e hind f] = 0 := by
  have ht := gvec_integral_tendsto
    (fun N => (preBrownianHilbertPartial P X hX e f N : Ω → ℝ))
    (preBrownianHilbertVariable P X hX e hind f) (fun _ => Lp.memLp _)
    (preBrownianHilbertVariable_L2_tendsto P X hX e hind f)
  simp only [preBrownianHilbertPartial_integral P X hX e f] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem preBrownianHilbertVariable_covariance (f g : H) :
    covariance (preBrownianHilbertVariable P X hX e hind f)
      (preBrownianHilbertVariable P X hX e hind g) P = inner ℝ f g := by
  have hf : MemLp (preBrownianHilbertVariable P X hX e hind f) 2 P := Lp.memLp _
  have hg : MemLp (preBrownianHilbertVariable P X hX e hind g) 2 P := Lp.memLp _
  rw [covariance_eq_sub hf hg,
    preBrownianHilbertVariable_integral P X hX e hind f,
    preBrownianHilbertVariable_integral P X hX e hind g, zero_mul, sub_zero]
  change (∫ ω, preBrownianHilbertVariable P X hX e hind f ω *
    preBrownianHilbertVariable P X hX e hind g ω ∂P) = _
  rw [gvec_integral_mul_eq_inner _ _ hf hg]
  simp only [preBrownianHilbertVariable, Lp.toLp_coeFn]
  exact preBrownianHilbertIsometry_inner P X hX e hind f g

theorem preBrownianHilbertVariable_law (f : H) :
    HasLaw (preBrownianHilbertVariable P X hX e hind f)
      (gaussianReal 0 (‖f‖₊^2)) P := by
  have hg := preBrownianHilbertVariable_gaussian P X hX e hind f
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, preBrownianHilbertVariable_integral P X hX e hind f]
  congr 1
  rw [← covariance_self hg.aemeasurable, preBrownianHilbertVariable_covariance P X hX e hind,
    real_inner_self_eq_norm_sq]
  change ((‖f‖₊ : ℝ)^2).toNNReal = ‖f‖₊^2
  rw [← NNReal.coe_pow, Real.toNNReal_coe]

end ProSto.Brownian
