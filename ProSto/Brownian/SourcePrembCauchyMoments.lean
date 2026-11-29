import ProSto.Brownian.SourcePrembHilbertConstruction

/-! The Cauchy and moment proof for the original Gaussian Hilbert series
in the French text, lines 1367–1383. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) (hind : iIndepFun X P)

omit [IsProbabilityMeasure P] in
private theorem source_partial_sum_ae (c : ℕ → ℝ) (s : Finset ℕ) :
    (⇑(∑ n ∈ s, c n • preBrownianNormalLp P X hX n : Lp ℝ 2 P)) =ᵐ[P]
      (fun ω => ∑ n ∈ s, c n * X n ω) := by
  have he (n : ℕ) := (Lp.coeFn_smul (c n) (preBrownianNormalLp P X hX n)).trans
    ((preBrownianNormalLp_ae P X hX n).fun_comp (fun x => c n • x))
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun n => c n • preBrownianNormalLp P X hX n),
    ae_all_iff.mpr he] with ω hω ha
  exact hω.trans (Finset.sum_congr rfl fun n _ => ha n)

include hX hind in
private theorem source_finite_normal_second_moment (c : ℕ → ℝ) (s : Finset ℕ) :
    (∫ ω, (∑ n ∈ s, c n * X n ω)^2 ∂P) = ∑ n ∈ s, c n ^ 2 := by
  let L := ∑ n ∈ s, c n • preBrownianNormalLp P X hX n
  calc
    _ = inner ℝ L L := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [source_partial_sum_ae P X hX c s] with ω hω
      change _ ^ 2 = L ω * L ω
      change L ω = _ at hω
      rw [hω,sq]
    _ = _ := by
      simpa [L,sq] using (preBrownianNormalLp_orthonormal P X hX hind).inner_sum c c s

private theorem source_coefficient_parseval (f : SourcePreBrownianHilbert) :
    HasSum (fun n => inner ℝ f (e n)^2) (‖f‖^2) := by
  simpa only [real_inner_self_eq_norm_sq,← sq, real_inner_comm (e _) f] using e.hasSum_inner_mul_inner f f

include hind in
/-- Cauchy control is uniform in the number of terms after the starting index. -/
theorem premb_source_cauchy_tail (f : SourcePreBrownianHilbert) :
    let c := fun n => inner ℝ f (e n)
    (∀ p q : ℕ, (∫ ω, (∑ n ∈ Finset.Icc p (p+q), c n*X n ω)^2 ∂P) =
      ∑ n ∈ Finset.Icc p (p+q), c n^2) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q : ℕ,
      (∫ ω, (∑ n ∈ Finset.Icc p (p+q), c n*X n ω)^2 ∂P) < ε) ∧
    CauchySeq (fun N : ℕ => preBrownianHilbertPartial P X hX e f N) := by
  let c := fun n => inner ℝ f (e n)
  have h := source_finite_normal_second_moment P X hX hind c
  refine ⟨fun p q => h _,?_,(preBrownianHilbertSeries_tendsto P X hX e hind f).cauchySeq⟩
  intro ε hε
  have hs := (source_coefficient_parseval e f).tendsto_sum_nat.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs ε hε
  refine ⟨N,fun p hp q => ?_⟩
  rw [h _,← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sub _ (by omega)]
  have hh := hN (p+q+1) (by omega) p hp
  rw [Real.dist_eq] at hh
  exact (le_abs_self _).trans_lt hh

/-- The expectations and second moments of the actual partial sums converge to
those of the limit. Parseval gives their value and L² Gaussian closure gives its law. -/
theorem premb_source_moment_limits (f : SourcePreBrownianHilbert) :
    let c := fun n => inner ℝ f (e n)
    let S := fun (N : ℕ) ω => ∑ n ∈ Finset.range N, c n*X n ω
    let Y := preBrownianHilbertVariable P X hX e hind f
    (∀ N, HasGaussianLaw (S N) P) ∧
    Tendsto (fun N => ∫ ω, S N ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) ∧
    Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂P)) ∧
    (∫ ω, Y ω ∂P) = 0 ∧ (∫ ω, Y ω ^ 2 ∂P) = ∑' n, c n^2 ∧
    HasSum (fun n => c n^2) (‖f‖^2) ∧
    Tendsto (fun N => eLpNorm (fun ω => S N ω - Y ω) 2 P) atTop (𝓝 0) ∧
    HasLaw Y (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  let c := fun n => inner ℝ f (e n)
  let S := fun (N : ℕ) ω => ∑ n ∈ Finset.range N, c n*X n ω
  let Y := preBrownianHilbertVariable P X hX e hind f
  have hpart (N : ℕ) : preBrownianHilbertPartial P X hX e f N =ᵐ[P] S N :=
    source_partial_sum_ae P X hX c _
  have hmean (N : ℕ) : (∫ ω, S N ω ∂P) = 0 := (integral_congr_ae (hpart N)).symm.trans
    (preBrownianHilbertPartial_integral P X hX e f N)
  have hzero : (∫ ω, Y ω ∂P) = 0 := preBrownianHilbertVariable_integral P X hX e hind f
  have hsecond : (∫ ω, Y ω^2 ∂P) = ‖f‖^2 := by
    simpa only [Y,preBrownianHilbertVariable,sq,real_inner_self_eq_norm_sq] using (premb_source_isometry_expansion
      P X hX e hind f f 0 0).2.2.2
  have hp := source_coefficient_parseval e f
  have hL := premb_source_linear_series P X hX e hind f
  refine ⟨fun N => (preBrownianHilbertPartial_gaussian P X hX e hind f N).congr (hpart N),
    ?_,?_,hzero,hsecond.trans hp.tsum_eq.symm,hp,hL.2.1,hL.2.2⟩
  · change Tendsto (fun N => ∫ ω, S N ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P))
    simp only [hmean,hzero]
    exact tendsto_const_nhds
  · rw [hsecond]
    exact hp.tendsto_sum_nat.congr' (Eventually.of_forall fun N =>
      (source_finite_normal_second_moment P X hX hind c (Finset.range N)).symm)

end ProSto.Brownian
