import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ConditionalProbability
import ProSto.Conditioning.SourceCompactVolumeProbability

/-! Hausdorff uniform law of an embedded compact boundaryless manifold, and
normalization of a supplied positive intrinsic volume,
`ch-conditionnement.tex`, lines 1006–1010. -/
open Set Filter Topology MeasureTheory Manifold Metric Module ProbabilityTheory
open scoped Manifold ENNReal

noncomputable section
namespace ProSto.Conditioning

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [ChartedSpace E M]

/-- In the model dimension, the image of a compact manifold under a C¹ map
has finite Hausdorff mass. A finite collection of local Lipschitz bounds
controls the images of compact coordinate balls. -/
theorem source_compact_manifold_image_hausdorff_lt_top [CompactSpace M]
    {f : M → F} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f) :
    Measure.hausdorffMeasure (finrank ℝ E) (range f) < ∞ := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let d := (finrank ℝ E : ℝ)
  have hlocal (x : M) : ∃ U ∈ 𝓝 x, Measure.hausdorffMeasure d (f '' U) < ∞ := by
    let c := extChartAt 𝓘(ℝ,E) x
    let g : E → F := f ∘ c.symm
    have hdiff : ContDiffAt ℝ 1 g (c x) := by
      have hd := (contMDiffAt_iff_source.mp (hf x))
      rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at hd
      exact hd.contDiffAt
    obtain ⟨K,t,ht,hK⟩ := hdiff.exists_lipschitzOnWith
    obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
    let S := closedBall (c x) r
    let U := c.source ∩ c ⁻¹' S
    have hU : U ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (closedBall_mem_nhds _ hr))
    refine ⟨U,hU,lt_of_le_of_lt (measure_mono (show f '' U ⊆ g '' S from ?_)) ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨c y, hy.2, congrArg f (c.left_inv hy.1)⟩
    · refine lt_of_le_of_lt ((hK.mono hball).hausdorffMeasure_image_le (by positivity : 0 ≤ d)) ?_
      have hs : Measure.hausdorffMeasure d S < ∞ := (isCompact_closedBall _ _).measure_lt_top
      exact ENNReal.mul_lt_top (by dsimp [d]; rw [ENNReal.rpow_natCast]; finiteness) hs
  choose U hU hfin using hlocal
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  have hcover : range f ⊆ ⋃ x ∈ s, f '' U x := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion₂.mpr ⟨y,hy,mem_image_of_mem f hxy⟩
  exact lt_of_le_of_lt (measure_mono hcover) <| lt_of_le_of_lt
    (measure_biUnion_finset_le s _) (ENNReal.sum_lt_top.mpr (fun x _ => hfin x))

/-- A C¹ immersion has positive Hausdorff mass in its model dimension.
The normal-form chart supplies an ambient C¹ projection back to model
coordinates; a Lipschitz bound sends a piece of the image onto a neighborhood. -/
theorem source_immersion_image_hausdorff_pos {f : M → F} (x : M)
    (h : IsImmersionAt 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f x) :
    0 < Measure.hausdorffMeasure (finrank ℝ E) (range f) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let d := (finrank ℝ E : ℝ)
  let p : F → E := fun z => (h.equiv.symm (h.codChart z)).1
  have hc : ContDiffAt ℝ 1 h.codChart (f x) :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).contDiffAt
  have hp : ContDiffAt ℝ 1 p (f x) := (h.equiv.symm.contDiff.contDiffAt.comp (f x) hc).fst
  obtain ⟨K,t,ht,hK⟩ := hp.exists_lipschitzOnWith
  let U := h.domChart.source ∩ f ⁻¹' t
  have hU : U ∈ 𝓝 x := inter_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source)
    (h.continuousAt.preimage_mem_nhds ht)
  have hleft (y : M) (hy : y ∈ h.domChart.source) : p (f y) = h.domChart y := by
    have hmem : h.domChart y ∈ (h.domChart.extend 𝓘(ℝ,E)).target := by
      simpa using h.domChart.map_source hy
    have hcoord := h.writtenInCharts hmem
    have he : h.codChart (f y) = h.equiv (h.domChart y,0) := by
      simpa [Function.comp_apply,h.domChart.left_inv hy] using hcoord
    simp [p,he]
  have hcover : h.domChart '' U ⊆ p '' (range f ∩ t) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨f y, ⟨mem_range_self y, hy.2⟩, hleft y hy.1⟩
  have hpos : 0 < Measure.hausdorffMeasure d (h.domChart '' U) :=
    Measure.measure_pos_of_mem_nhds _ (h.domChart.image_mem_nhds h.mem_domChart_source hU)
  by_contra! hz
  have hzero : Measure.hausdorffMeasure d (range f ∩ t) = 0 :=
    measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp hz)
  have hle := (hK.mono (s := range f ∩ t) inter_subset_right).hausdorffMeasure_image_le
    (by positivity : 0 ≤ d)
  have := hpos.trans_le ((measure_mono hcover).trans hle)
  simp [hzero] at this

/-- The ambient uniform law carried by a nonempty compact embedded manifold.
Both Hausdorff mass bounds follow from the embedding and compactness. -/
theorem source_compact_embedded_manifold_uniform_law [CompactSpace M] [Nonempty M]
    {f : M → F} (hf : IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f) :
    let H := Measure.hausdorffMeasure (finrank ℝ E) (X := F)
    0 < H (range f) ∧ H (range f) < ∞ ∧
    ∃ Q : ProbabilityMeasure F, (Q : Measure F) (range f) = 1 ∧
      ∀ A : Set F, (Q : Measure F) A = (H (range f))⁻¹ * H (range f ∩ A) := by
  intro H
  obtain ⟨x⟩ := ‹Nonempty M›
  have hp := source_immersion_image_hausdorff_pos x (hf.isImmersion.isImmersionAt x)
  have hfin := source_compact_manifold_image_hausdorff_lt_top hf.contMDiff
  have hmeas : MeasurableSet (range f) := (isCompact_range hf.isEmbedding.continuous).measurableSet
  let Q : ProbabilityMeasure F := ⟨ProbabilityTheory.cond H (range f),
    cond_isProbabilityMeasure_of_finite hp.ne' hfin.ne⟩
  exact ⟨hp,hfin,Q,cond_apply_self hp.ne' hfin.ne,cond_apply hmeas _⟩

/-- On a nonempty compact space, a volume measure finite on compact sets
and positive on nonempty open sets gives the usual probability ratios
without imposing separate total-mass assumptions. -/
theorem source_positive_compact_volume_normalization
    {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [CompactSpace T] [Nonempty T]
    (V : Measure T) [IsFiniteMeasureOnCompacts V] [V.IsOpenPosMeasure] :
    0 < V univ ∧ V univ < ∞ ∧
    ∀ A : Set T, (sourceNormalizedCompactVolumeLaw V : Measure T) A = (V univ)⁻¹ * V A := by
  let μ : FiniteMeasure T := ⟨V,sourceCompactSpace_volume_isFinite V⟩
  have hp := isOpen_univ.measure_pos V univ_nonempty
  have hf : V univ < ∞ := isCompact_univ.measure_lt_top
  have hmass : (μ.mass : ℝ≥0∞) = V univ := FiniteMeasure.ennreal_mass
  have hne : μ ≠ 0 := by
    intro hz
    have hz' : (μ.mass : ℝ≥0∞) = 0 := by simp [hz]
    exact hp.ne' (hmass.symm.trans hz')
  refine ⟨hp,hf,?_⟩
  intro A
  change (μ.normalize : Measure T) A = _
  rw [μ.toMeasure_normalize_eq_of_nonzero hne, Measure.smul_apply]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (μ.mass_nonzero_iff.mpr hne),hmass]
  rfl

end ProSto.Conditioning
