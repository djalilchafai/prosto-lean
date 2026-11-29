import ProSto.Brownian.SourcePrembHilbertConstruction

/-! Finite Gaussian series on an arbitrary compact time interval. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

abbrev simulationTimeHilbert (T : ℝ≥0) := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))

private def timeIndicator (T t : ℝ≥0) : simulationTimeHilbert T :=
  indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t))
    (measure_ne_top _ _) (1 : ℝ)

private theorem timeIndicator_inner {T t : ℝ≥0} (ht : t ≤ T) (f : simulationTimeHilbert T) :
    inner ℝ (timeIndicator T t) f = ∫ u in (0 : ℝ)..t, f u := by
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun _ hu => ⟨hu.1.le,hu.2.trans ht⟩
  rw [timeIndicator,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_le (show (0:ℝ) ≤ (t : ℝ) from t.property)]
  exact congrArg (fun μ : Measure ℝ => ∫ u, f u ∂μ) (Measure.restrict_restrict_of_subset hsub)

private theorem timeIndicator_norm_sq {T t : ℝ≥0} (ht : t ≤ T) :
    ‖timeIndicator T t‖^2 = (t : ℝ) := by
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun _ hu => ⟨hu.1.le,hu.2.trans ht⟩
  rw [← real_inner_self_eq_norm_sq,timeIndicator,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    inter_self,measureReal_def,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub,
    Real.volume_Ioc,sub_zero]
  exact ENNReal.toReal_ofReal t.property

/-- The full cylinder law of the finite series is the image of n+1
independent standard normals by the printed finite-sum map. At each time
the variance is exactly the squared coefficient sum, bounded by t. -/
theorem source_finite_gaussian_series_simulation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (T : ℝ≥0)
    (e : Fin (n+1) → simulationTimeHilbert T) (he : Orthonormal ℝ e)
    (Z : Fin (n+1) → Ω → ℝ) (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hi : iIndepFun Z P) :
    let c := fun (t : Iic T) i => ∫ u in (0 : ℝ)..(t.val : ℝ), e i u
    let F := fun (z : Fin (n+1) → ℝ) (t : Iic T) => ∑ i, c t i*z i
    let B := fun (t : Iic T) ω => ∑ i, c t i*Z i ω
    HasLaw (fun ω t => B t ω) ((Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)).map F) P ∧
      ∀ t : Iic T, HasGaussianLaw (B t) P ∧ P[B t] = 0 ∧
        Var[B t;P] = ∑ i, (c t i)^2 ∧ (∑ i, (c t i)^2) ≤ (t.val : ℝ) := by
  let c := fun (t : Iic T) i => ∫ u in (0 : ℝ)..(t.val : ℝ), e i u
  let F := fun (z : Fin (n+1) → ℝ) (t : Iic T) => ∑ i, c t i*z i
  have hF : Measurable F := Measurable.of_eval fun t =>
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
  refine ⟨(hasLaw_map hF.aemeasurable).comp (hi.hasLaw_pi hz),?_⟩
  intro t
  let V := fun i ω => c t i * Z i ω
  have hind : iIndepFun V P := hi.comp (fun i z => c t i*z) (fun _ => measurable_id.const_mul _)
  have hg (i) : HasGaussianLaw (V i) P := (hz i).hasGaussianLaw.fun_smul (c t i)
  have hgauss := hind.hasGaussianLaw_fun_sum hg
  have hmean (i) : P[V i] = 0 := by
    dsimp [V]
    rw [integral_const_mul,(hz i).integral_eq,integral_id_gaussianReal,mul_zero]
  have hvar (i) : Var[V i;P] = (c t i)^2 := by
    dsimp [V]
    rw [variance_const_mul,(hz i).variance_eq,variance_id_gaussianReal]
    simp
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => (hg i).memLp_two)
    (fun i _ j _ hij => hind.indepFun hij)
  have hbe := he.sum_inner_products_le (s := Finset.univ) (timeIndicator T t)
  have hcoef (i) : ‖inner ℝ (e i) (timeIndicator T t)‖^2 = (c t i)^2 := by
    rw [real_inner_comm,timeIndicator_inner t.property,Real.norm_eq_abs,sq_abs]
  refine ⟨hgauss,?_,?_,?_⟩
  · change (∫ ω, ∑ i, V i ω ∂P) = 0
    rw [integral_finsetSum _ (fun i _ => (hg i).integrable)]
    simp only [hmean,Finset.sum_const_zero]
  · change variance (fun ω => ∑ i, V i ω) P = _
    rw [show (fun ω => ∑ i, V i ω) = ∑ i, V i by funext ω; simp only [Finset.sum_apply],hv]
    simp only [hvar,c]
  · simpa only [hcoef,timeIndicator_norm_sq t.property] using hbe

/-- Along a complete orthonormal basis the simulated partial sums converge
at each prescribed time in L² to the isonormal Brownian value, whose variance
is t; no completeness assumption is needed for the preceding finite draw. -/
theorem source_complete_gaussian_series_time_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) (e : HilbertBasis ℕ ℝ (simulationTimeHilbert T))
    (Z : ℕ → Ω → ℝ) (hz : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hi : iIndepFun Z P)
    (t : ℝ≥0) (ht : t ≤ T) :
    ∃ W : Ω → ℝ, HasLaw W (gaussianReal 0 t) P ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω =>
        (∑ k ∈ Finset.range (n+1), (∫ u in (0 : ℝ)..(t : ℝ), e k u)*Z k ω)-W ω) 2 P) atTop (𝓝 0) := by
  let f := timeIndicator T t
  let W := preBrownianHilbertVariable P Z hz e hi f
  have hv : ‖f‖₊^2 = t := by
    apply NNReal.eq
    exact timeIndicator_norm_sq ht
  refine ⟨W,by simpa only [hv] using preBrownianHilbertVariable_law P Z hz e hi f,?_⟩
  have htend := (preBrownianHilbertVariable_L2_tendsto P Z hz e hi f).comp (tendsto_add_atTop_nat 1)
  apply htend.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  have hpart := Lp.coeFn_fun_finsetSum (Finset.range (n+1))
    (fun k => inner ℝ f (e k) • preBrownianNormalLp P Z hz k)
  have hcoeff (k : ℕ) := (Lp.coeFn_smul (inner ℝ f (e k)) (preBrownianNormalLp P Z hz k)).trans
    ((preBrownianNormalLp_ae P Z hz k).fun_comp (fun z : ℝ => inner ℝ f (e k) • z))
  filter_upwards [hpart,ae_all_iff.mpr hcoeff] with ω hω hw
  change (∑ k ∈ Finset.range (n+1), inner ℝ f (e k) • preBrownianNormalLp P Z hz k : Lp ℝ 2 P) ω -
    W ω = _
  rw [hω]
  apply congrArg (fun x : ℝ => x-W ω)
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Function.comp_apply,smul_eq_mul,timeIndicator_inner ht,f] using hw k

end ProSto.Brownian
