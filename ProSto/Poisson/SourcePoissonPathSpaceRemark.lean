import ProSto.Poisson.PpsWeakMarkovFullSourceTheorem
import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Analysis.Real.Cardinality

/-!
# Path space of the PPS: cylinder sigma-algebra on càdlàg paths

Source: `ch-poisson.tex`, remark "Topologies fonctionnelles" (lines 730–739).

* `SourceCadlagSpace` is the space of càdlàg paths `ℝ_+ → ℕ` (right continuous
  with left limits), with the trace of the product (cylinder) sigma-algebra.
* The actual PPS is a measurable random variable with values in this space
  (equal almost surely to the original count path).
* A finite measure on this space is determined by its finite-dimensional
  distributions, equivalently by the joint laws of (initial value and)
  increments.
* The cylinder sigma-algebra is strictly smaller than the Borel
  sigma-algebra of the topology of pointwise convergence (product topology,
  restricted to càdlàg paths): it has at most continuum many sets, while the
  Borel sigma-algebra contains `2^𝔠` distinct open sets, built from the
  paths `1_{[x,∞)} + 1_{[3-x,∞)}`, `x ∈ [0,1)`.
-/
open MeasureTheory ProbabilityTheory Set Filter Cardinal
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- Càdlàg paths `ℝ_+ → ℕ`. -/
def SourceCadlag (f : ℝ≥0 → ℕ) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧ ∀ t : ℝ≥0, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)

/-- The càdlàg path space, with the subspace (cylinder) sigma-algebra and the
subspace topology of pointwise convergence. -/
abbrev SourceCadlagSpace := {f : ℝ≥0 → ℕ // SourceCadlag f}

theorem sourceCadlag_measurableSpace_eq :
    (inferInstance : MeasurableSpace SourceCadlagSpace) =
      MeasurableSpace.comap Subtype.val MeasurableSpace.pi := rfl

theorem sourceCadlag_of_monotone {f : ℝ≥0 → ℕ} (hm : Monotone f)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) : SourceCadlag f :=
  ⟨hr, fun t => ⟨_, hm.tendsto_nhdsLT t⟩⟩

theorem sourceCadlag_zero : SourceCadlag (fun _ => 0) :=
  sourceCadlag_of_monotone (fun _ _ _ => le_rfl) (fun _ => continuousWithinAt_const)

/-! ## Law determined by finite-dimensional distributions -/

/-- Two finite measures on càdlàg paths with the same finite-dimensional
distributions are equal. -/
theorem source_cadlag_law_ext (μ ν : Measure SourceCadlagSpace) [IsFiniteMeasure μ]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun f : SourceCadlagSpace => I.restrict f.val) =
      ν.map (fun f : SourceCadlagSpace => I.restrict f.val)) : μ = ν := by
  have hr (I : Finset ℝ≥0) : Measurable (fun f : SourceCadlagSpace => I.restrict f.val) :=
    (Finset.measurable_restrict I).comp measurable_subtypeVal
  have hcyl : ∀ (I : Finset ℝ≥0) (S : Set (I → ℕ)), MeasurableSet S →
      μ (Subtype.val ⁻¹' cylinder I S) = ν (Subtype.val ⁻¹' cylinder I S) := by
    intro I S hS
    have e : Subtype.val ⁻¹' cylinder I S = (fun f : SourceCadlagSpace => I.restrict f.val) ⁻¹' S :=
      rfl
    rw [e, ← Measure.map_apply (hr I) hS, ← Measure.map_apply (hr I) hS, h I]
  refine ext_of_generate_finite
    {s | ∃ t ∈ measurableCylinders (fun _ : ℝ≥0 => ℕ), Subtype.val ⁻¹' t = s} ?_
    (isPiSystem_measurableCylinders.comap Subtype.val) ?_ ?_
  · show MeasurableSpace.comap Subtype.val MeasurableSpace.pi = _
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    exact hcyl I S hS
  · have := hcyl ∅ univ MeasurableSet.univ
    simpa [cylinder] using this

/-- The finite-dimensional vector `(f(t_1),…,f(t_k))`. -/
def sourceCadlagVec {k : ℕ} (t : Fin k → ℝ≥0) (f : SourceCadlagSpace) : Fin k → ℕ :=
  fun i => f.val (t i)

theorem measurable_sourceCadlagVec {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable (sourceCadlagVec t) :=
  Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp measurable_subtypeVal

/-- Same statement with finite time vectors `(t_1,…,t_k)`. -/
theorem source_cadlag_law_ext_vec (μ ν : Measure SourceCadlagSpace) [IsFiniteMeasure μ]
    (h : ∀ (k : ℕ) (t : Fin k → ℝ≥0), μ.map (sourceCadlagVec t) = ν.map (sourceCadlagVec t)) :
    μ = ν := by
  apply source_cadlag_law_ext
  intro I
  let t : Fin I.card → ℝ≥0 := fun i => (I.equivFin.symm i).val
  let g : (Fin I.card → ℕ) → (I → ℕ) := fun v j => v (I.equivFin j)
  have hg : Measurable g := measurable_of_countable g
  have he : (fun f : SourceCadlagSpace => I.restrict f.val) = g ∘ sourceCadlagVec t := by
    funext f j
    simp [g, t, sourceCadlagVec]
  rw [he, ← Measure.map_map hg (measurable_sourceCadlagVec t),
    ← Measure.map_map hg (measurable_sourceCadlagVec t), h]

/-- Initial value and integer increments `f(t_{i+1})-f(t_i)`, `i<k`. -/
def sourceCadlagIncrements (k : ℕ) (t : ℕ → ℝ≥0) (f : SourceCadlagSpace) : ℕ × (Fin k → ℤ) :=
  (f.val (t 0), fun i => (f.val (t (i.val+1)) : ℤ) - f.val (t i.val))

theorem measurable_sourceCadlagIncrements (k : ℕ) (t : ℕ → ℝ≥0) :
    Measurable (sourceCadlagIncrements k t) := by
  have h : ∀ u, Measurable (fun f : SourceCadlagSpace => f.val u) :=
    fun u => (measurable_pi_apply u).comp measurable_subtypeVal
  refine Measurable.prodMk (h _) (Measurable.of_eval fun i => ?_)
  exact ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (h _)).sub
    ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (h _))

/-- "C'est-à-dire la loi jointe des accroissements": equal joint laws of the
initial value and increments imply equal laws on the càdlàg path space. -/
theorem source_cadlag_law_ext_increments (μ ν : Measure SourceCadlagSpace) [IsFiniteMeasure μ]
    (h : ∀ (k : ℕ) (t : ℕ → ℝ≥0),
      μ.map (sourceCadlagIncrements k t) = ν.map (sourceCadlagIncrements k t)) : μ = ν := by
  apply source_cadlag_law_ext_vec
  intro k s
  let t : ℕ → ℝ≥0 := fun j => if hj : j < k then s ⟨j, hj⟩ else 0
  let R : ℕ × (Fin k → ℤ) → (Fin k → ℕ) := fun p i =>
    ((p.1 : ℤ) + ∑ j ∈ Finset.range i.val,
      (if hj : j < k then p.2 ⟨j, hj⟩ else 0)).toNat
  have hR : Measurable R := measurable_of_countable R
  have he : sourceCadlagVec s = R ∘ sourceCadlagIncrements k t := by
    funext f i
    simp only [Function.comp_apply, R, sourceCadlagIncrements, sourceCadlagVec]
    have hsum : ∑ j ∈ Finset.range i.val,
        (if hj : j < k then ((f.val (t (j+1)) : ℤ) - f.val (t j)) else 0) =
        ∑ j ∈ Finset.range i.val, ((f.val (t (j+1)) : ℤ) - f.val (t j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dite_eq_left ((Finset.mem_range.mp hj).trans i.isLt)]
    have htel := Finset.sum_range_sub (fun j => (f.val (t j) : ℤ)) i.val
    rw [hsum, htel]
    have hti : t i.val = s i := by simp [t, i.isLt]
    simp only [hti]
    omega
  rw [he, ← Measure.map_map hR (measurable_sourceCadlagIncrements k t),
    ← Measure.map_map hR (measurable_sourceCadlagIncrements k t), h]

/-! ## The PPS as a càdlàg-path-valued random variable -/

/-- Regular clocks: positive waits and unbounded arrivals (a measurable event). -/
def sourceGoodClock (w : ℕ → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ k : ℕ, ∃ n, (k : ℝ) < sourcePoissonArrival w n

theorem measurableSet_sourceGoodClock : MeasurableSet {w : ℕ → ℝ | sourceGoodClock w} := by
  have h1 : MeasurableSet {w : ℕ → ℝ | ∀ i, 0 < w i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {w : ℕ → ℝ | ∀ k : ℕ, ∃ n, (k : ℝ) < sourcePoissonArrival w n} := by
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_sourcePoissonArrival n)
  exact h1.inter h2

theorem sourceGoodClock_unbounded {w : ℕ → ℝ} (h : sourceGoodClock w) (x : ℝ) :
    ∃ n, x < sourcePoissonArrival w n := by
  obtain ⟨n, hn⟩ := h.2 ⌈x⌉₊
  exact ⟨n, (Nat.le_ceil x).trans_lt hn⟩

theorem sourceCadlag_path {w : ℕ → ℝ} (h : sourceGoodClock w) : SourceCadlag (sourcePoissonPath w) :=
  sourceCadlag_of_monotone
    (fun a b hab => sourcePoissonCount_mono w a b a.prop (by exact_mod_cast hab) h.1
      (sourceGoodClock_unbounded h))
    (sourcePoissonPath_rightContinuous_all w)

open Classical in
/-- The PPS as a random variable in the càdlàg path space (the original path
on regular clocks, the zero path on the null exceptional event). -/
def sourcePoissonCadlagPath {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) : SourceCadlagSpace :=
  ⟨if sourceGoodClock (fun i => E i ω) then sourcePoissonIidPath E ω else fun _ => 0, by
    split_ifs with h
    · exact sourceCadlag_path h
    · exact sourceCadlag_zero⟩

/-- Remark, first sentence and characterization: the PPS is a measurable
random variable with values in càdlàg paths with the cylinder sigma-algebra,
almost surely equal to the original path; its law has the PPS
finite-dimensional distributions and is the unique finite measure on this
space with them. -/
theorem source_poisson_cadlag_random_variable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Measurable (sourcePoissonCadlagPath E) ∧
    (∀ᵐ ω ∂P, (sourcePoissonCadlagPath E ω).val = sourcePoissonIidPath E ω) ∧
    (∀ I : Finset ℝ≥0, (P.map (sourcePoissonCadlagPath E)).map
        (fun f : SourceCadlagSpace => I.restrict f.val) =
      (sourcePoissonProcessLaw rate).map I.restrict) ∧
    (∀ ν : Measure SourceCadlagSpace, (∀ I : Finset ℝ≥0,
        ν.map (fun f : SourceCadlagSpace => I.restrict f.val) =
          (sourcePoissonProcessLaw rate).map I.restrict) →
      ν = P.map (sourcePoissonCadlagPath E)) := by
  have hZ : Measurable (fun ω i => E i ω) := measurable_pi_iff.mpr hE
  have hpathm : Measurable (sourcePoissonIidPath E) := measurable_sourcePoissonPath.comp hZ
  have hm : Measurable (sourcePoissonCadlagPath E) := by
    refine Measurable.subtype_mk ?_
    exact Measurable.ite (measurableSet_sourceGoodClock.preimage hZ) hpathm measurable_const
  have hae : ∀ᵐ ω ∂P, (sourcePoissonCadlagPath E ω).val = sourcePoissonIidPath E ω := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
    have hg : sourceGoodClock (fun i => E i ω) := ⟨hω.1, fun k => hω.2 k⟩
    simp [sourcePoissonCadlagPath, hg]
  have hpath := sourcePoisson_iid_path_law P E hE rate hr hlaw hind
  have hfdd : ∀ I : Finset ℝ≥0, (P.map (sourcePoissonCadlagPath E)).map
      (fun f : SourceCadlagSpace => I.restrict f.val) =
      (sourcePoissonProcessLaw rate).map I.restrict := by
    intro I
    have hr' : Measurable (fun f : SourceCadlagSpace => I.restrict f.val) :=
      (Finset.measurable_restrict I).comp measurable_subtypeVal
    rw [Measure.map_map hr' hm, ← hpath.map_eq, Measure.map_map (Finset.measurable_restrict I) hpathm]
    apply Measure.map_congr
    filter_upwards [hae] with ω hω
    simp only [Function.comp_apply, hω]
  refine ⟨hm, hae, hfdd, fun ν hν => ?_⟩
  have hr0 : Measurable (fun f : SourceCadlagSpace => (∅ : Finset ℝ≥0).restrict f.val) :=
    (Finset.measurable_restrict _).comp measurable_subtypeVal
  have hlawp : IsProbabilityMeasure (sourcePoissonProcessLaw rate) := by
    rw [← hpath.map_eq]; exact (Measure.isProbabilityMeasure_map_iff hpathm.aemeasurable).mpr inferInstance
  have hνu : ν univ = sourcePoissonProcessLaw rate univ := by
    have h0 := congrArg (fun μ : Measure _ => μ univ) (hν ∅)
    simpa only [Measure.map_apply hr0 MeasurableSet.univ,
      Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, preimage_univ] using h0
  have : IsFiniteMeasure ν := ⟨by rw [hνu]; exact measure_lt_top _ _⟩
  exact source_cadlag_law_ext ν _ fun I => (hν I).trans (hfdd I).symm

/-! ## Strict inclusion in the Borel sigma-algebra of pointwise convergence -/

theorem continuous_sourceCadlag_eval (u : ℝ≥0) :
    Continuous (fun f : SourceCadlagSpace => f.val u) :=
  (continuous_apply u).comp continuous_subtypeVal

theorem source_cadlag_cylinder_le_borel :
    (inferInstance : MeasurableSpace SourceCadlagSpace) ≤ borel SourceCadlagSpace := by
  rw [sourceCadlag_measurableSpace_eq]
  have hval : Measurable[borel SourceCadlagSpace] (Subtype.val : SourceCadlagSpace → ℝ≥0 → ℕ) := by
    refine (@measurable_pi_iff SourceCadlagSpace ℝ≥0 (fun _ => ℕ) (borel SourceCadlagSpace) _ _).mpr
      fun u => ?_
    intro s _
    exact MeasurableSpace.measurableSet_generateFrom
      ((isOpen_discrete s).preimage (continuous_sourceCadlag_eval u))
  exact hval.comap_le

/-- A fixed countable dense subset of `ℝ≥0`. -/
def sourcePathDense : Set ℝ≥0 := Classical.choose (TopologicalSpace.exists_countable_dense ℝ≥0)

theorem sourcePathDense_countable : sourcePathDense.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).1

theorem sourcePathDense_dense : Dense sourcePathDense :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).2

/-- Countable generating family of the cylinder sigma-algebra on càdlàg paths. -/
def sourceCadlagGenerators : Set (Set SourceCadlagSpace) :=
  range (fun p : sourcePathDense × ℕ => {f : SourceCadlagSpace | f.val p.1 = p.2})

theorem sourceCadlag_measurable_generated (u : ℝ≥0) :
    Measurable[MeasurableSpace.generateFrom sourceCadlagGenerators]
      (fun f : SourceCadlagSpace => f.val u) := by
  have hd : ∀ d ∈ sourcePathDense,
      Measurable[MeasurableSpace.generateFrom sourceCadlagGenerators]
        (fun f : SourceCadlagSpace => f.val d) := by
    intro d hd s _
    have he : (fun f : SourceCadlagSpace => f.val d) ⁻¹' s =
        ⋃ k ∈ s, {f : SourceCadlagSpace | f.val d = k} := by
      ext f; simp
    rw [he]
    exact MeasurableSet.biUnion (to_countable s) fun k _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨(⟨d, hd⟩, k), rfl⟩
  have hseq : ∀ j : ℕ, ∃ d ∈ sourcePathDense, u < d ∧ d < u + (1/2 : ℝ≥0)^j := by
    intro j
    obtain ⟨d, hdD, hd⟩ := sourcePathDense_dense.exists_between
      (lt_add_of_pos_right u (pow_pos (by norm_num : (0:ℝ≥0) < 1/2) j))
    exact ⟨d, hdD, hd.1, hd.2⟩
  choose d hdD hd1 hd2 using hseq
  have hlim : Tendsto d atTop (𝓝[Ici u] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun j => (hd1 j).le⟩
    have h0 : Tendsto (fun j : ℕ => u + (1/2 : ℝ≥0)^j) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ≥0) ≤ 1/2)
          (by norm_num : (1/2 : ℝ≥0) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun j => (hd1 j).le) (fun j => (hd2 j).le)
  refine @measurable_of_tendsto_metrizable SourceCadlagSpace ℕ
    (MeasurableSpace.generateFrom sourceCadlagGenerators) _ _ _ _
    (fun j (f : SourceCadlagSpace) => f.val (d j)) _ (fun j => hd _ (hdD j)) ?_
  refine tendsto_pi_nhds.mpr fun f => ?_
  exact (f.prop.1 u).tendsto.comp hlim

theorem sourceCadlag_cylinder_eq_generated :
    (inferInstance : MeasurableSpace SourceCadlagSpace) =
      MeasurableSpace.generateFrom sourceCadlagGenerators := by
  apply le_antisymm
  · rw [sourceCadlag_measurableSpace_eq]
    exact Measurable.comap_le ((@measurable_pi_iff SourceCadlagSpace ℝ≥0 (fun _ => ℕ)
      (MeasurableSpace.generateFrom sourceCadlagGenerators) _ _).mpr sourceCadlag_measurable_generated)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨d, k⟩, rfl⟩
    exact (measurableSet_singleton k).preimage
      ((measurable_pi_apply (d : ℝ≥0)).comp measurable_subtypeVal)

theorem source_cadlag_cylinder_card_le :
    #{s : Set SourceCadlagSpace | MeasurableSet s} ≤ 𝔠 := by
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := sourceCadlagGenerators) (by
      have hc : sourceCadlagGenerators.Countable := by
        have := sourcePathDense_countable.to_subtype
        exact countable_range _
      exact hc.le_aleph0.trans aleph0_le_continuum)
  have he : {s : Set SourceCadlagSpace | MeasurableSet s} =
      {s | MeasurableSet[MeasurableSpace.generateFrom sourceCadlagGenerators] s} := by
    rw [← sourceCadlag_cylinder_eq_generated]
  rw [he]; exact h

/-- The two-jump test paths `1_{[x,∞)} + 1_{[3-x,∞)}`. -/
def sourceTwoJump (x : ℝ) (u : ℝ≥0) : ℕ :=
  (if x ≤ (u : ℝ) then 1 else 0) + (if 3 - x ≤ (u : ℝ) then 1 else 0)

theorem sourceStep_rightCont (a : ℝ) (u : ℝ≥0) :
    ContinuousWithinAt (fun v : ℝ≥0 => if a ≤ (v : ℝ) then 1 else 0) (Ici u) u := by
  by_cases h : a ≤ (u : ℝ)
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have : a ≤ (v : ℝ) := h.trans (by exact_mod_cast hv)
    simp [h, this]
  · apply tendsto_const_nhds.congr'
    have hU : ∀ᶠ v : ℝ≥0 in 𝓝 u, (v : ℝ) < a :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))
    filter_upwards [nhdsWithin_le_nhds hU] with v hv
    simp [h, not_le.mpr hv]

theorem sourceTwoJump_cadlag (x : ℝ) : SourceCadlag (sourceTwoJump x) := by
  refine sourceCadlag_of_monotone ?_ fun u => ?_
  · intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    unfold sourceTwoJump
    apply add_le_add
    · split_ifs with h1 h2 <;> first | exact le_rfl | omega | exact absurd (h1.trans hab') h2
    · split_ifs with h1 h2 <;> first | exact le_rfl | omega | exact absurd (h1.trans hab') h2
  · exact (sourceStep_rightCont x u).add (sourceStep_rightCont (3 - x) u)

/-- Open neighbourhood isolating the test path with parameter `y`. -/
def sourceIsolating (y : ℝ) : Set SourceCadlagSpace :=
  {f | f.val y.toNNReal = 1 ∧ f.val (3 - y).toNNReal = 2}

theorem isOpen_sourceIsolating (y : ℝ) : IsOpen (sourceIsolating y) :=
  ((isOpen_discrete {1}).preimage (continuous_sourceCadlag_eval _)).inter
    ((isOpen_discrete {2}).preimage (continuous_sourceCadlag_eval _))

theorem sourceTwoJump_mem_isolating {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    (⟨sourceTwoJump x, sourceTwoJump_cadlag x⟩ : SourceCadlagSpace) ∈ sourceIsolating y ↔
      x = y := by
  have h1 : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal _ hy.1
  have h2 : (((3 - y).toNNReal : ℝ≥0) : ℝ) = 3 - y := Real.coe_toNNReal _ (by linarith [hy.2])
  simp only [sourceIsolating, mem_ofPred_eq, sourceTwoJump, h1, h2]
  have hA : ¬ (3 - x ≤ y) := by linarith [hx.2, hy.2]
  have hB : x ≤ 3 - y := by linarith [hx.2, hy.2]
  simp only [hA, hB, ite_false, ite_true, add_zero]
  constructor
  · rintro ⟨ha, hb⟩
    have hxy : x ≤ y := by by_contra h; simp [h] at ha
    have hyx : 3 - x ≤ 3 - y := by by_contra h; simp [h] at hb
    linarith
  · rintro rfl
    simp

/-- **Strictness**: the cylinder sigma-algebra of the càdlàg path space is
strictly smaller than the Borel sigma-algebra of the topology of pointwise
convergence. -/
theorem source_cadlag_cylinder_lt_borel :
    (inferInstance : MeasurableSpace SourceCadlagSpace) < borel SourceCadlagSpace := by
  refine lt_of_le_of_ne source_cadlag_cylinder_le_borel fun heq => ?_
  let U : Set (Ico (0:ℝ) 1) → Set SourceCadlagSpace := fun X => ⋃ x ∈ X, sourceIsolating x.val
  have hU : ∀ X, MeasurableSet[borel SourceCadlagSpace] (U X) := fun X =>
    MeasurableSpace.measurableSet_generateFrom
      (show IsOpen (U X) from isOpen_biUnion fun x _ => isOpen_sourceIsolating x.val)
  have hinj : Function.Injective (fun X : Set (Ico (0:ℝ) 1) =>
      (⟨U X, by have h := hU X; rw [← heq] at h; exact h⟩ :
        {s : Set SourceCadlagSpace | MeasurableSet s})) := by
    have key : ∀ (X : Set (Ico (0:ℝ) 1)) (x : Ico (0:ℝ) 1),
        (⟨sourceTwoJump x.val, sourceTwoJump_cadlag x.val⟩ : SourceCadlagSpace) ∈ U X ↔ x ∈ X := by
      intro X x
      simp only [U, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨y, hy, hmem⟩
        have := (sourceTwoJump_mem_isolating x.prop y.prop).mp hmem
        rwa [Subtype.ext this]
      · intro hx
        exact ⟨x, hx, (sourceTwoJump_mem_isolating x.prop x.prop).mpr rfl⟩
    intro X Y hXY
    have hXY' : U X = U Y := congrArg Subtype.val hXY
    ext x
    rw [← key X x, ← key Y x, hXY']
  have hle := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_Ico_real (by norm_num : (0:ℝ) < 1)] at hle
  exact absurd (hle.trans source_cadlag_cylinder_card_le) (not_le.mpr (Cardinal.cantor 𝔠))

end ProSto.Poisson
