import ProSto.Brownian.UnitShiftedLegendreOrthogonality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The actual shifted Legendre polynomials, normalized in real L²([0,1]),
form a Hilbert basis of the time space used by the Gaussian series. -/
open MeasureTheory Polynomial Set Filter
open scoped Polynomial Topology ENNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

private abbrev unitMeasure := (volume : Measure ℝ).restrict (Icc 0 1)
private instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure, Real.volume_Icc]⟩

private theorem polynomial_memLp (p : ℝ[X]) : MemLp (fun x => p.eval x) 2 unitMeasure := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  exact MemLp.of_bound p.continuous.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private def polyLp (p : ℝ[X]) : SourcePreBrownianHilbert :=
  (polynomial_memLp p).toLp (fun x => p.eval x)

private theorem polyLp_ae (p : ℝ[X]) : (polyLp p : ℝ → ℝ) =ᵐ[unitMeasure] fun x => p.eval x :=
  MemLp.coeFn_toLp _

private def polynomialToUnitLp : ℝ[X] →ₗ[ℝ] SourcePreBrownianHilbert where
  toFun := polyLp
  map_add' p q := by
    apply Lp.ext
    filter_upwards [polyLp_ae (p+q),polyLp_ae p,polyLp_ae q,Lp.coeFn_add (polyLp p) (polyLp q)]
      with x h hp hq he
    simp only [h, he, Pi.add_apply, hp, hq, eval_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [polyLp_ae (c • p),polyLp_ae p,Lp.coeFn_smul c (polyLp p)] with x h hp he
    simpa only [RingHom.id_apply, he, Pi.smul_apply, hp, eval_smul] using h

private theorem polynomialToUnitLp_dense : DenseRange polynomialToUnitLp := by
  intro y
  apply closure_minimal (s := range (BoundedContinuousFunction.toLp 2 unitMeasure ℝ :
    (BoundedContinuousFunction ℝ ℝ) →L[ℝ] SourcePreBrownianHilbert)) _ isClosed_closure
    ((BoundedContinuousFunction.toLp_denseRange ℝ unitMeasure ℝ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)) y)
  rintro _ ⟨f,rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε/2) (by positivity)
  refine ⟨polynomialToUnitLp p, ⟨p,rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hB : ∀ᵐ x ∂unitMeasure, ‖(polyLp p - BoundedContinuousFunction.toLp 2 unitMeasure ℝ f) x‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc
      : MeasurableSet (Icc (0:ℝ) 1)), polyLp_ae p, BoundedContinuousFunction.coeFn_toLp 2 unitMeasure ℝ f,
      Lp.coeFn_sub (polyLp p) (BoundedContinuousFunction.toLp 2 unitMeasure ℝ f)]
      with x hx h1 h2 he
    simpa only [he, Pi.sub_apply, h1, h2, Real.norm_eq_abs] using (hp x hx).le
  have h := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε/2) hB
  simp only [show measureUnivNNReal unitMeasure = 1 from by simp [measureUnivNNReal],
    NNReal.coe_one, Real.one_rpow, one_mul] at h
  exact h.trans_lt (by linarith : ε/2 < ε)

private theorem polyLp_nonzero {p : ℝ[X]} (hp : p ≠ 0) : polyLp p ≠ 0 := by
  intro he
  have h := polyLp_ae p
  rw [he] at h
  have haz : ∀ᵐ x ∂unitMeasure, p.eval x = (0 : ℝ[X]).eval x := by
    filter_upwards [h, Lp.coeFn_zero ℝ 2 unitMeasure] with x h1 h2
    simpa using h1.symm.trans h2
  apply hp
  apply Polynomial.eq_of_infinite_eval_eq
  intro hfin
  have hz := hfin.measure_zero unitMeasure
  have hone := (mem_ae_iff_prob_eq_one hfin.measurableSet).mp haz
  exact zero_ne_one (hz.symm.trans hone)

private theorem polyLp_inner (p q : ℝ[X]) :
    inner ℝ (polyLp p) (polyLp q) = ∫ x in (0:ℝ)..1, p.eval x * q.eval x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [polyLp_ae p,polyLp_ae q] with x hp hq
  simp [hp,hq,mul_comm]

private def legendreLp (n : ℕ) : SourcePreBrownianHilbert := polyLp (unitShiftedLegendre n)

private def polySequence : Polynomial.Sequence ℝ :=
  ⟨unitShiftedLegendre,unitShiftedLegendre_degree⟩

/-- The normalization uses the actual unit-interval L² norm of the shifted
Legendre polynomial. This fixes magnitudes and preserves its conventional sign. -/
def sourceUnitLegendre (n : ℕ) : SourcePreBrownianHilbert := ‖legendreLp n‖⁻¹ • legendreLp n

private theorem norm_legendre_ne_zero (n : ℕ) : ‖legendreLp n‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (polyLp_nonzero (polySequence.ne_zero n))

theorem sourceUnitLegendre_orthonormal : Orthonormal ℝ sourceUnitLegendre := by
  constructor
  · intro n
    simpa [sourceUnitLegendre, norm_smul] using inv_mul_cancel₀ (norm_legendre_ne_zero n)
  · intro i j hij
    have hz {a b : ℕ} (hab : a < b) : inner ℝ (legendreLp a) (legendreLp b) = 0 := by
      rw [legendreLp, legendreLp, polyLp_inner]
      exact unitShiftedLegendre_orthogonal_lower b _ (by simpa [unitShiftedLegendre_degree] using hab)
    have h : inner ℝ (legendreLp i) (legendreLp j) = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hz h
      · rw [real_inner_comm]; exact hz h
    simp [sourceUnitLegendre, real_inner_smul_left, real_inner_smul_right, h]

/-- The normalized shifted Legendre system is a Hilbert basis of the source's
literal real space L²([0,1],dt). -/
theorem source_unit_legendre_hilbert_basis :
    ∃ e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert, (e : ℕ → SourcePreBrownianHilbert) =
      sourceUnitLegendre := by
  let K := Submodule.span ℝ (range sourceUnitLegendre)
  have hmem (n : ℕ) : legendreLp n ∈ K := by
    have h := K.smul_mem ‖legendreLp n‖ (Submodule.subset_span (mem_range_self n) :
      sourceUnitLegendre n ∈ K)
    simpa only [sourceUnitLegendre, smul_smul, mul_inv_cancel₀ (norm_legendre_ne_zero _),
      one_smul] using h
  have hpoly : ∀ p, polynomialToUnitLp p ∈ K := by
    have h : Submodule.span ℝ (range polySequence) ≤ K.comap polynomialToUnitLp :=
      Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hmem n)
    rw [polySequence.span (fun n => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (polySequence.ne_zero n)))] at h
    exact fun p => h trivial
  have hc : ⊤ ≤ K.topologicalClosure := by
    intro x _
    apply closure_minimal (s := Set.range polynomialToUnitLp) _ (Submodule.isClosed_topologicalClosure K)
      (polynomialToUnitLp_dense x)
    rintro _ ⟨p,rfl⟩
    exact Submodule.le_topologicalClosure K (hpoly p)
  exact ⟨HilbertBasis.mk sourceUnitLegendre_orthonormal hc, HilbertBasis.coe_mk _ _⟩

end ProSto.Brownian
