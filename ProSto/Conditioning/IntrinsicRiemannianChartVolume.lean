import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Riemannian volume in preferred manifold charts

The tangent inner product and the inverse coordinate frame determine a positive
continuous Gram-determinant density. Its transformation rule identifies the density
on chart overlaps, so weighted Euclidean volume gives compatible local Borel measures.
The final lemma identifies the density with the absolute volume factor of the frame
and hence proves independence of the chosen orthonormal basis.
-/

open Set MeasureTheory Bundle Manifold Module
open scoped Bundle ContDiff Manifold ENNReal Topology
noncomputable section
namespace ProSto.Conditioning.IntrinsicRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "TM" => TangentSpace 𝓘(ℝ,E) (M := M)
local notation "triv" => trivializationAt E TM

/-- The square root of the Gram determinant of the actual Riemannian
inner product on tangent vectors in a coordinate frame. -/
def chartDensity (b : OrthonormalBasis ι ℝ E) (c x : M) : ℝ :=
  √(Matrix.gram ℝ (fun i => (triv c).localFrame b.toBasis i x)).det

omit [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E TM] in
theorem chartDensity_pos (b : OrthonormalBasis ι ℝ E) (c : M) {x : M}
    (hx : x ∈ (triv c).baseSet) : 0 < chartDensity b c x := by
  unfold chartDensity
  apply Real.sqrt_pos.mpr
  apply Matrix.PosDef.det_pos
  apply Matrix.posDef_gram_iff_linearIndependent.mpr
  exact ((triv c).isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E) 1 b.toBasis).linearIndependent hx

omit [FiniteDimensional ℝ E] in
theorem continuousOn_chartDensity (b : OrthonormalBasis ι ℝ E) (c : M) :
    ContinuousOn (chartDensity b c) (triv c).baseSet := by
  let h := (triv c).isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E) 1 b.toBasis
  have hg : ContinuousOn
      (fun x => Matrix.gram ℝ (fun i => (triv c).localFrame b.toBasis i x))
      (triv c).baseSet := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (h.contMDiffOn i).continuousOn.inner_bundle (h.contMDiffOn j).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at hg ⊢
  exact Real.continuous_sqrt.comp hg.matrix_det

/-- The pointwise linear-coordinate change rule. -/
theorem sqrtGram_change {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis ι ℝ E) (F : E →ₗ[ℝ] V) (D : E →ₗ[ℝ] E) :
    √(Matrix.gram ℝ (fun i => F (D (b i)))).det =
      |D.det| * √(Matrix.gram ℝ (fun i => F (b i))).det := by
  have hs (f : E →ₗ[ℝ] V) :
      √(Matrix.gram ℝ (fun i => f (b i))).det = f.normDet := by
    have h := f.normDet_sq_eq_det_gram b
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      congrArg Real.sqrt h.symm |>.trans (Real.sqrt_sq f.normDet_nonneg)
  change √(Matrix.gram ℝ (fun i => (F ∘ₗ D) (b i))).det = _
  rw [hs, hs, LinearMap.normDet_comp_of_finrank_eq D F rfl,
    LinearMap.normDet_eq_norm_det, Real.norm_eq_abs, mul_comm]

omit [IsContinuousRiemannianBundle E TM] in
/-- On the overlap of two actual manifold charts the two local densities differ
by the absolute determinant of the chart transition derivative. -/
theorem chartDensity_change (b : OrthonormalBasis ι ℝ E) (c k x : M)
    (hc : x ∈ (triv c).baseSet) (hk : x ∈ (triv k).baseSet) :
    chartDensity b c x = |(tangentCoordChange 𝓘(ℝ, E) c k x).det| * chartDensity b k x := by
  let F := ((triv k).linearEquivAt ℝ x hk).symm.toLinearMap
  let D := (tangentCoordChange 𝓘(ℝ, E) c k x).toLinearMap
  have eqc (i : ι) : (triv c).localFrame b.toBasis i x = F (D (b i)) := by
    have hv := (tangentBundleCore 𝓘(ℝ, E) M).trivializationAt_coordChange_eq ⟨hc,hk⟩ (b i)
    change (triv c).coordChangeL ℝ (triv k) x (b i) = D (b i) at hv
    rw [← hv, Trivialization.coe_coordChangeL _ _ ⟨hc,hk⟩,
      (triv c).localFrame_apply_of_mem_baseSet b.toBasis hc]
    change _ = ((triv k).linearEquivAt ℝ x hk).symm (((triv k).linearEquivAt ℝ x hk) _ )
    exact (LinearEquiv.symm_apply_apply _ _).symm
  have eqk (i : ι) : (triv k).localFrame b.toBasis i x = F (b i) := by
    rw [(triv k).localFrame_apply_of_mem_baseSet b.toBasis hk]
    rfl
  unfold chartDensity
  simp_rw [eqc, eqk]
  exact sqrtGram_change b F D

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

open scoped Classical in
/-- Give the inverse preferred chart a measurable value outside its target. -/
def chartInverse (c : M) : E → M :=
  (chartAt E c).target.piecewise (chartAt E c).symm (fun _ => c)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle TM] [IsContinuousRiemannianBundle E TM] in
theorem chartInverse_measurable (c : M) : Measurable (chartInverse (E := E) c) := by
  classical
  exact (chartAt E c).continuousOn_symm.measurable_piecewise continuousOn_const (chartAt E c).open_target.measurableSet

/-- Local Riemannian measure, mapped from the weighted Euclidean volume on a chart. -/
def chartVolume (b : OrthonormalBasis ι ℝ E) (c : M) : Measure M :=
  ((volume.withDensity (fun u : E => ENNReal.ofReal (chartDensity b c ((chartAt E c).symm u)))).restrict
    (chartAt E c).target).map (chartInverse (E := E) c)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle TM] [IsContinuousRiemannianBundle E TM] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
private theorem chartSet (c : M) {s : Set M} (hsc : s ⊆ (chartAt E c).source) :
    (chartInverse (E := E) c ⁻¹' s) ∩ (chartAt E c).target = (chartAt E c) '' s := by
  classical
  change _ = (chartAt E c).toPartialEquiv '' s
  rw [(chartAt E c).toPartialEquiv.image_eq_target_inter_inv_preimage hsc]
  change _ = (chartAt E c).target ∩ (chartAt E c).symm ⁻¹' s
  ext y
  by_cases h : y ∈ (chartAt E c).target <;> simp [chartInverse, h]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle TM] [IsContinuousRiemannianBundle E TM] in
theorem chartImage_measurable (c : M) {s : Set M} (hs : MeasurableSet s)
    (hsc : s ⊆ (chartAt E c).source) : MeasurableSet ((chartAt E c) '' s) := by
  rw [← chartSet c hsc]
  exact (chartInverse_measurable c hs).inter (chartAt E c).open_target.measurableSet

omit [IsContinuousRiemannianBundle E TM] in
theorem chartVolume_apply (b : OrthonormalBasis ι ℝ E) (c : M) {s : Set M}
    (hs : MeasurableSet s) (hsc : s ⊆ (chartAt E c).source) :
    chartVolume b c s = ∫⁻ u in (chartAt E c) '' s,
      ENNReal.ofReal (chartDensity b c ((chartAt E c).symm u)) := by
  rw [chartVolume,Measure.map_apply (chartInverse_measurable c) hs,
    Measure.restrict_apply (chartInverse_measurable c hs), chartSet c hsc,
    withDensity_apply _ (chartImage_measurable c hs hsc)]

omit [IsContinuousRiemannianBundle E TM] in
theorem chartVolume_agree (b : OrthonormalBasis ι ℝ E) (c k : M) {s : Set M}
    (hs : MeasurableSet s) (hsc : s ⊆ (chartAt E c).source) (hsk : s ⊆ (chartAt E k).source) :
    chartVolume b c s = chartVolume b k s := by
  let ec := chartAt E c
  let ek := chartAt E k
  let tr := ek ∘ ec.symm
  let dt := fun u => tangentCoordChange 𝓘(ℝ, E) c k (ec.symm u)
  have him : tr '' (ec '' s) = ek '' s := by
    rw [image_image]
    refine Set.image_congr fun x hx => ?_
    simp [tr, ec.left_inv (hsc hx)]
  have hinj : InjOn tr (ec '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have he : ek x = ek y := by simpa [tr,ec.left_inv (hsc hx),ec.left_inv (hsc hy)] using h
    rw [ek.injOn (hsk hx) (hsk hy) he]
  have hd : ∀ u ∈ ec '' s, HasFDerivWithinAt tr (dt u) (ec '' s) u := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E))
      (x := c) (y := k) (z := x) ⟨by simpa only [extChartAt_source] using hsc hx,
        by simpa only [extChartAt_source] using hsk hx⟩
    rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ] at h
    dsimp only [dt]
    rw [ec.left_inv (hsc hx)]
    exact h.hasFDerivWithinAt
  rw [chartVolume_apply b c hs hsc, chartVolume_apply b k hs hsk]
  change _ = ∫⁻ u in ek '' s, ENNReal.ofReal (chartDensity b k (ek.symm u))
  rw [←him,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (chartImage_measurable c hs hsc) hd hinj]
  apply setLIntegral_congr_fun (chartImage_measurable c hs hsc)
  rintro _ ⟨x,hx,rfl⟩
  change ENNReal.ofReal (chartDensity b c (ec.symm (ec x))) =
    ENNReal.ofReal |(dt (ec x)).det| * ENNReal.ofReal (chartDensity b k (ek.symm (tr (ec x))))
  simp only [dt,tr,Function.comp_apply,ec.left_inv (hsc hx),ek.left_inv (hsk hx)]
  rw [chartDensity_change b c k x (hsc hx) (hsk hx), ENNReal.ofReal_mul (abs_nonneg _)]

/-- The density in Euclidean coordinates, evaluated on the chart target. -/
def coordinateDensity (b : OrthonormalBasis ι ℝ E) (c : M) (u : E) : ℝ :=
  chartDensity b c ((chartAt E c).symm u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
theorem coordinateDensity_continuousOn (b : OrthonormalBasis ι ℝ E) (c : M) :
    ContinuousOn (coordinateDensity b c) (chartAt E c).target :=
  (continuousOn_chartDensity b c).comp (chartAt E c).continuousOn_symm
    (fun _ h => (chartAt E c).map_target h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [IsContinuousRiemannianBundle E TM] in
theorem coordinateDensity_pos (b : OrthonormalBasis ι ℝ E) (c : M) {u : E}
    (hu : u ∈ (chartAt E c).target) : 0 < coordinateDensity b c u :=
  chartDensity_pos b c ((chartAt E c).map_target hu)

def coordinateVolume (b : OrthonormalBasis ι ℝ E) (c : M) : Measure E :=
  volume.withDensity (fun u => ENNReal.ofReal (coordinateDensity b c u))

omit [IsContinuousRiemannianBundle E TM] in
theorem coordinateVolume_agree (b : OrthonormalBasis ι ℝ E) (c k : M) {s : Set M}
    (hs : MeasurableSet s) (hsc : s ⊆ (chartAt E c).source) (hsk : s ⊆ (chartAt E k).source) :
    coordinateVolume b c ((chartAt E c) '' s) = coordinateVolume b k ((chartAt E k) '' s) := by
  have h := chartVolume_agree b c k hs hsc hsk
  simpa only [coordinateVolume,withDensity_apply _ (chartImage_measurable c hs hsc),
    withDensity_apply _ (chartImage_measurable k hs hsk),coordinateDensity,
    chartVolume_apply b c hs hsc,chartVolume_apply b k hs hsk] using h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E TM] in
theorem chartDensity_eq_normDet (b : OrthonormalBasis ι ℝ E) (c x : M) (hx : x ∈ (triv c).baseSet) :
    chartDensity b c x = ((triv c).linearEquivAt ℝ x hx).symm.toLinearMap.normDet := by
  let F := ((triv c).linearEquivAt ℝ x hx).symm.toLinearMap
  have h (i : ι) : (triv c).localFrame b.toBasis i x = F (b i) := by
    rw [(triv c).localFrame_apply_of_mem_baseSet b.toBasis hx]
    rfl
  unfold chartDensity
  simp_rw [h]
  exact (congrArg Real.sqrt (F.normDet_sq_eq_det_gram b).symm).trans
    (Real.sqrt_sq F.normDet_nonneg)

end ProSto.Conditioning.IntrinsicRiemannian
