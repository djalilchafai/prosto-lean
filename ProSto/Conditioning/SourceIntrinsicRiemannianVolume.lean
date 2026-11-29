import ProSto.Conditioning.IntrinsicRiemannianChartVolume
import ProSto.Conditioning.SourceCompactManifoldUniformLaws
import Mathlib.Topology.Order.Compact

/-! The intrinsic volume of a finite-dimensional Riemannian manifold is
determined by its Gram-determinant densities in charts. The measure is
locally finite and open-positive. On a nonempty compact manifold its
normalization is the uniform probability, `ch-conditionnement.tex`, lines
1007–1010. -/
open Set Filter Topology MeasureTheory Bundle Manifold Module
open scoped ENNReal Manifold Bundle ContDiff

noncomputable section
namespace ProSto.Conditioning.IntrinsicRiemannian

/-- A possibly uncountable family of compatible local measures glues uniquely
when a countable subfamily covers the space. Each local equality is tested on
all measurable subsets of the patch. -/
theorem existsUnique_measure_of_countable_subcover
    {M I : Type*} [MeasurableSpace M] (U : I → Set M) (hU : ∀ i, MeasurableSet (U i))
    (c : ℕ → I) (hc : (⋃ n, U (c n)) = univ) (μ : I → Measure M)
    (compat : ∀ i j A, MeasurableSet A → A ⊆ U i → A ⊆ U j → μ i A = μ j A) :
    ∃! V : Measure M, ∀ i A, MeasurableSet A → A ⊆ U i → V A = μ i A := by
  let D := disjointed (fun n => U (c n))
  have hd (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed (fun n => hU (c n)) n
  have hs (n : ℕ) : D n ⊆ U (c n) := disjointed_subset _ _
  have hun : (⋃ n, D n) = univ := iUnion_disjointed.trans hc
  have splitMass (V : Measure M) (A : Set M) (hA : MeasurableSet A) :
      V A = ∑' n, V (A ∩ D n) := by
    have hu : ⋃ n, A ∩ D n = A := by rw [← inter_iUnion, hun, inter_univ]
    calc
      V A = V (⋃ n, A ∩ D n) := congrArg _ hu.symm
      _ = _ := measure_iUnion ((disjoint_disjointed _).mono fun i j h => h.mono
        (show A ∩ D i ⊆ D i from inter_subset_right)
        (show A ∩ D j ⊆ D j from inter_subset_right)) (fun n => hA.inter (hd n))
  let V := Measure.sum (fun n => (μ (c n)).restrict (D n))
  have formula (A : Set M) (hA : MeasurableSet A) : V A = ∑' n, μ (c n) (A ∩ D n) := by
    simp only [V, Measure.sum_apply _ hA, Measure.restrict_apply hA]
  refine ⟨V, ?_, ?_⟩
  · intro i A hA hAi
    rw [formula A hA, splitMass (μ i) A hA]
    exact tsum_congr (fun n => compat _ _ _ (hA.inter (hd n))
      (inter_subset_right.trans (hs n)) (inter_subset_left.trans hAi))
  · intro W hW
    apply Measure.ext
    intro A hA
    rw [splitMass W A hA, formula A hA]
    exact tsum_congr (fun n => hW _ _ (hA.inter (hd n)) (inter_subset_right.trans (hs n)))

/-- Positivity on open chart subsets and finiteness on compact chart subsets
pass to the global measure. Local compactness is required only of the model. -/
theorem chart_volume_locally_finite_open_pos {M H : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] [ChartedSpace H M]
    (ν : M → Measure H) (V : Measure M)
    (hV : ∀ x A, MeasurableSet A → A ⊆ (chartAt H x).source → V A = ν x ((chartAt H x) '' A))
    (hfin : ∀ x C, IsCompact C → C ⊆ (chartAt H x).target → ν x C < ⊤)
    (hpos : ∀ x U, IsOpen U → U.Nonempty → U ⊆ (chartAt H x).target → 0 < ν x U) :
    IsLocallyFiniteMeasure V ∧ V.IsOpenPosMeasure := by
  constructor
  · constructor
    intro x
    let e := chartAt H x
    have hx : x ∈ e.source := mem_chart_source H x
    obtain ⟨L, hL, hLt, hc⟩ := local_compact_nhds (e.open_target.mem_nhds (e.map_source hx))
    let U := e.symm '' interior L
    have hu : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_interior
      (interior_subset.trans hLt)
    have hxu : x ∈ U := ⟨e x, mem_interior_iff_mem_nhds.mpr hL, e.left_inv hx⟩
    have hs : U ⊆ e.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact e.map_target (hLt (interior_subset hz))
    refine ⟨U, hu.mem_nhds hxu, ?_⟩
    rw [hV x U hu.measurableSet hs]
    apply lt_of_le_of_lt (measure_mono (t := L) ?_) (hfin x L hc hLt)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change e (e.symm z) ∈ L
    rw [e.right_inv (hLt (interior_subset hz))]
    exact interior_subset hz
  · constructor
    rintro A hA ⟨x, hx⟩
    let e := chartAt H x
    let U := A ∩ e.source
    have hu : IsOpen U := hA.inter e.open_source
    have hxu : x ∈ U := ⟨hx, mem_chart_source H x⟩
    have hh : 0 < V U := by
      rw [hV x U hu.measurableSet inter_subset_right]
      exact hpos x _ (e.isOpen_image_of_subset_source hu inter_subset_right)
        ⟨_, mem_image_of_mem e hxu⟩ (fun _ ⟨_, hy, he⟩ => he ▸ e.map_source hy.2)
    exact (hh.trans_le (measure_mono inter_subset_left)).ne'

/-- A positive continuous local real density times an open-positive reference
measure is finite on compact chart subsets and positive on open chart subsets.
The density outside the chart may be arbitrary. -/
theorem coordinate_density_compact_open {H : Type*} [TopologicalSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] (base : Measure H)
    [IsFiniteMeasureOnCompacts base] [base.IsOpenPosMeasure]
    (T : Set H) (hT : IsOpen T) (w : H → ℝ) (hw : ContinuousOn w T)
    (hp : ∀ z ∈ T, 0 < w z) :
    let ν := base.withDensity (fun z => ENNReal.ofReal (w z))
    (∀ C, IsCompact C → C ⊆ T → ν C < ⊤) ∧
    (∀ U, IsOpen U → U.Nonempty → U ⊆ T → 0 < ν U) := by
  intro ν
  constructor
  · intro C hC hCT
    obtain ⟨R, hR⟩ := hC.bddAbove_image (hw.mono hCT)
    rw [withDensity_apply _ hC.measurableSet]
    apply lt_of_le_of_lt (setLIntegral_mono' hC.measurableSet
      (g := fun _ => ENNReal.ofReal R) (fun z hz => ENNReal.ofReal_le_ofReal (hR (mem_image_of_mem w hz))))
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.measure_lt_top
  · rintro U hU ⟨z, hz⟩ hUT
    have hzpos := hp z (hUT hz)
    have hzcont : ContinuousAt w z := (hw z (hUT hz)).continuousAt (hT.mem_nhds (hUT hz))
    have hnh : U ∩ {v | w z / 2 < w v} ∈ 𝓝 z :=
      inter_mem (hU.mem_nhds hz) (hzcont.preimage_mem_nhds (Ioi_mem_nhds (by linarith : w z / 2 < w z)))
    obtain ⟨J, hJsub, hJ, hzJ⟩ := mem_nhds_iff.mp hnh
    have hJpos := hJ.measure_pos base ⟨z, hzJ⟩
    have hlower : 0 < ∫⁻ v in J, ENNReal.ofReal (w v) ∂base := by
      apply lt_of_lt_of_le _ (setLIntegral_mono' hJ.measurableSet (f := fun _ => ENNReal.ofReal (w z / 2))
        (fun v hv => ENNReal.ofReal_le_ofReal (hJsub hv).2.le))
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hzpos)).ne' hJpos.ne'
    rw [withDensity_apply _ hU.measurableSet]
    exact hlower.trans_le (lintegral_mono_set (hJsub.trans inter_subset_left))

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single locally finite, open-positive measure realizes the metric density
in every chart. A countable subcover is sufficient for the gluing, and the
result is characterized on the whole atlas. -/
theorem existsUnique_intrinsic_volume [SigmaCompactSpace M] (b : OrthonormalBasis ι ℝ E) :
    ∃! V : Measure M, IsLocallyFiniteMeasure V ∧ V.IsOpenPosMeasure ∧
      ∀ c A, MeasurableSet A → A ⊆ (chartAt E c).source →
        V A = ∫⁻ z in (chartAt E c) '' A, ENNReal.ofReal (coordinateDensity b c z) := by
  cases isEmpty_or_nonempty M with
  | inl hm =>
    let _ := hm
    exact ⟨0, ⟨inferInstance, ⟨fun U _ ⟨x, _⟩ => isEmptyElim x⟩, fun x => isEmptyElim x⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  | inr hm =>
    let e := fun c : M => chartAt E c
    obtain ⟨s, hsc, hU⟩ := countable_cover_nhds_of_sigmaCompact fun x : M => chart_source_mem_nhds E x
    have hsne : s.Nonempty := by
      by_contra! he
      simp [he] at hU
      exact Set.univ_nonempty.ne_empty hU.symm
    obtain ⟨c, hc⟩ := hsc.exists_eq_range hsne
    rw [hc, biUnion_range] at hU
    obtain ⟨V, hV, huniq⟩ := existsUnique_measure_of_countable_subcover (fun x => (e x).source)
      (fun x => (e x).open_source.measurableSet) c hU (chartVolume b)
      (fun x y A hA hx hy => chartVolume_agree b x y hA hx hy)
    have hcoord x A (hA : MeasurableSet A) (hs : A ⊆ (e x).source) :
        V A = coordinateVolume b x ((e x) '' A) := by
      rw [hV x A hA hs, chartVolume_apply b x hA hs, coordinateVolume,
        withDensity_apply _ (chartImage_measurable x hA hs)]
      rfl
    have hweight (x : M) := coordinate_density_compact_open (volume : Measure E) (e x).target (e x).open_target
      (coordinateDensity b x) (coordinateDensity_continuousOn b x) (fun z hz => coordinateDensity_pos b x hz)
    obtain ⟨hfinite, hpositive⟩ := chart_volume_locally_finite_open_pos (coordinateVolume b) V hcoord
      (fun x => (hweight x).1) (fun x => (hweight x).2)
    refine ⟨V, ⟨hfinite, hpositive, ?_⟩, ?_⟩
    · intro x A hA hs
      exact (hV x A hA hs).trans (chartVolume_apply b x hA hs)
    · intro W hW
      exact huniq W (fun x A hA hs => (hW.2.2 x A hA hs).trans (chartVolume_apply b x hA hs).symm)

variable (E M) in
/-- The Borel measure locally obtained by integrating the Riemannian
volume density against Lebesgue measure in the model. -/
def intrinsicVolume [SigmaCompactSpace M] : Measure M :=
  Classical.choose (existsUnique_intrinsic_volume (M := M) (stdOrthonormalBasis ℝ E))

/-- The intrinsic volume has its metric chart formula in any orthonormal
basis. This also identifies it uniquely and shows independence of that basis. -/
theorem intrinsicVolume_spec [SigmaCompactSpace M] (b : OrthonormalBasis ι ℝ E) :
    let V := intrinsicVolume E M
    IsLocallyFiniteMeasure V ∧ V.IsOpenPosMeasure ∧
    (∀ c A, MeasurableSet A → A ⊆ (chartAt E c).source →
      V A = ∫⁻ z in (chartAt E c) '' A, ENNReal.ofReal (coordinateDensity b c z)) ∧
    ∀ W : Measure M, (∀ c A, MeasurableSet A → A ⊆ (chartAt E c).source →
      W A = ∫⁻ z in (chartAt E c) '' A, ENNReal.ofReal (coordinateDensity b c z)) → W = V := by
  intro V
  let std := stdOrthonormalBasis ℝ E
  obtain ⟨hs, hu⟩ := Classical.choose_spec (existsUnique_intrinsic_volume (M := M) std)
  have hb (c : M) (A : Set M) (hA : MeasurableSet A) (hx : A ⊆ (chartAt E c).source) :
      (∫⁻ z in (chartAt E c) '' A, ENNReal.ofReal (coordinateDensity std c z)) =
      ∫⁻ z in (chartAt E c) '' A, ENNReal.ofReal (coordinateDensity b c z) := by
    apply setLIntegral_congr_fun (chartImage_measurable c hA hx)
    rintro _ ⟨z, hz, rfl⟩
    simp only [coordinateDensity, (chartAt E c).left_inv (hx hz)]
    rw [chartDensity_eq_normDet std c z (hx hz), chartDensity_eq_normDet b c z (hx hz)]
  refine ⟨hs.1, hs.2.1, fun c A hA hx => (hs.2.2 c A hA hx).trans (hb c A hA hx), ?_⟩
  intro W hW
  have hcoord (c : M) (A : Set M) (hA : MeasurableSet A) (hx : A ⊆ (chartAt E c).source) :
      W A = coordinateVolume std c ((chartAt E c) '' A) := by
    rw [coordinateVolume, withDensity_apply _ (chartImage_measurable c hA hx)]
    exact (hW c A hA hx).trans (hb c A hA hx).symm
  have hproperties (c : M) := coordinate_density_compact_open (volume : Measure E) (chartAt E c).target
    (chartAt E c).open_target (coordinateDensity std c) (coordinateDensity_continuousOn std c)
    (fun z hz => coordinateDensity_pos std c hz)
  obtain ⟨hfin, hpos⟩ := chart_volume_locally_finite_open_pos (coordinateVolume std) W hcoord
    (fun c => (hproperties c).1) (fun c => (hproperties c).2)
  exact hu W ⟨hfin, hpos, fun c A hA hx => (hW c A hA hx).trans (hb c A hA hx).symm⟩

/-- On a compact nonempty Riemannian manifold the intrinsic volume has
strictly positive finite mass. Its normalized probability assigns every
Borel event its relative intrinsic volume. -/
theorem compact_intrinsic_volume_uniform_law [Nonempty M] [CompactSpace M] :
    let V := intrinsicVolume E M
    0 < V univ ∧ V univ < ⊤ ∧
    ∃ Q : ProbabilityMeasure M, ∀ A : Set M, (Q : Measure M) A = (V univ)⁻¹ * V A := by
  intro V
  obtain ⟨hfin, hpos, _⟩ := intrinsicVolume_spec (M := M) (stdOrthonormalBasis ℝ E)
  let _ : IsLocallyFiniteMeasure V := hfin
  let _ : V.IsOpenPosMeasure := hpos
  obtain ⟨h₀, h₁, hQ⟩ := source_positive_compact_volume_normalization V
  exact ⟨h₀, h₁, sourceNormalizedCompactVolumeLaw V, hQ⟩

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
/-- Every orthonormal basis and every preferred chart give the unit density
for the standard Riemannian tangent metric on a vector space. -/
theorem flat_chartDensity_eq_one (b : OrthonormalBasis ι ℝ E) (c x : E) : chartDensity b c x = 1 := by
  let t := trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) c
  have hx : x ∈ t.baseSet := mem_univ x
  have frame (i : ι) : t.localFrame b.toBasis i x = (show TangentSpace 𝓘(ℝ, E) x from b i) := by
    rw [t.localFrame_apply_of_mem_baseSet b.toBasis hx]
    change (t.linearEquivAt ℝ x hx).symm (b i) = _
    rw [Trivialization.linearEquivAt_symm_apply, ← t.symmL_apply (R := ℝ) hx]
    rw [TangentBundle.symmL_model_space]
    rfl
  unfold chartDensity
  change √(Matrix.gram ℝ (fun i => t.localFrame b.toBasis i x)).det = 1
  simp_rw [frame]
  change √(Matrix.gram ℝ (fun i => b i)).det = 1
  rw [Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal]
  simp

end

section Flat
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The standard tangent metric on an inner-product space is continuous. -/
theorem flat_continuous_metric : IsContinuousRiemannianBundle D (TangentSpace 𝓘(ℝ, D) : D → Type _) := by
  let g := (riemannianMetricVectorSpace D).toContinuousRiemannianMetric
  exact ⟨⟨g.inner, g.continuous, fun _ _ _ => rfl⟩⟩

attribute [local instance] flat_continuous_metric

/-- On the standard Euclidean model the intrinsic volume is ordinary Lebesgue measure. -/
theorem intrinsicVolume_flat_eq_volume : intrinsicVolume D D = (volume : Measure D) := by
  let b := stdOrthonormalBasis ℝ D
  have hspec := intrinsicVolume_spec (M := D) b
  symm
  apply hspec.2.2.2
  intro c A hA _
  simp only [coordinateDensity, flat_chartDensity_eq_one, ENNReal.ofReal_one]
  simp
  change volume A = volume (id '' A)
  rw [image_id]
end Flat

end ProSto.Conditioning.IntrinsicRiemannian
