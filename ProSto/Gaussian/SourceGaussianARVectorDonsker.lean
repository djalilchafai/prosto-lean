import ProSto.Gaussian.SourceGaussianARCriticalWalk
import ProSto.Gaussian.InfiniteGaussianArrayLaw
import ProSto.Brownian.DonskerFullSourceTheorem
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Vector polygonal Donsker limit for the critical Gaussian AR walk.
The interpolation and compact-open path law are exactly the convention in
`ch-brownien.tex:167–193`. -/

open MeasureTheory ProbabilityTheory Filter Set
open ProSto.Brownian
open scoped Topology NNReal BigOperators
noncomputable section

namespace ProSto.Gaussian

def sourceGaussianARScalar (d : ℕ) (i : Fin d) (n : ℕ)
    (ω : SourceGaussianARPath d) : ℝ := (ω n).ofLp i

theorem sourceGaussianARPairCoordinates_measurable (d : ℕ) :
    Measurable (gaussianArrayPairCoordinates d) := by
  change Measurable (fun ω : SourceGaussianARPath d =>
    fun p : ℕ × Fin d => (ω p.1).ofLp p.2)
  fun_prop

theorem sourceGaussianARScalar_measurable (d : ℕ) (i : Fin d) (n : ℕ) :
    Measurable (sourceGaussianARScalar d i n) := by
  change Measurable (fun ω : SourceGaussianARPath d => (ω n).ofLp i)
  fun_prop

theorem sourceGaussianARScalar_hasLaw (d : ℕ) (i : Fin d) (n : ℕ) :
    HasLaw (sourceGaussianARScalar d i n) (gaussianReal 0 1) (sourceGaussianARLaw d) := by
  refine ⟨(sourceGaussianARScalar_measurable d i n).aemeasurable, ?_⟩
  change (sourceGaussianARLaw d).map (fun ω => (ω n).ofLp i) = gaussianReal 0 1
  calc
    _ = ((sourceGaussianARLaw d).map (gaussianArrayPairCoordinates d)).map
          (fun f : ℕ × Fin d → ℝ => f (n, i)) := by
            rw [Measure.map_map (by fun_prop) (sourceGaussianARPairCoordinates_measurable d)]
            rfl
    _ = (Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1)).map
          (fun f => f (n, i)) := by
            change ((Measure.infinitePi
              (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
                (gaussianArrayPairCoordinates d)).map _ = _
            rw [gaussianArrayPairCoordinates_law]
    _ = gaussianReal 0 1 := Measure.infinitePi_map_eval _ (n, i)

def gaussianArrayToCoordinateSequences (d : ℕ) :
    MeasurableEquiv (ℕ × Fin d → ℝ) (Fin d → ℕ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin d => ℝ)
      (Equiv.prodComm (Fin d) ℕ)).symm.trans
    (MeasurableEquiv.curry (Fin d) ℕ ℝ)

theorem gaussianArrayLaw_to_coordinateSequences (d : ℕ) :
    (Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1)).map
      (gaussianArrayToCoordinateSequences d) =
      Measure.infinitePi (fun _ : Fin d =>
        Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin d => ℝ)
    (Equiv.prodComm (Fin d) ℕ)
  have h := Measure.infinitePi_map_piCongrLeft
    (fun _ : ℕ × Fin d => gaussianReal 0 1) (Equiv.prodComm (Fin d) ℕ)
  have hs : (Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1)).map e.symm =
      Measure.infinitePi (fun _ : Fin d × ℕ => gaussianReal 0 1) := by
    calc
      _ = ((Measure.infinitePi (fun _ : Fin d × ℕ => gaussianReal 0 1)).map e).map e.symm := by
        rw [← h]
      _ = _ := MeasurableEquiv.map_symm_map e
  change (Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1)).map
      ((MeasurableEquiv.curry (Fin d) ℕ ℝ) ∘ e.symm) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hs]
  exact Measure.infinitePi_map_curry (fun _ _ => gaussianReal 0 1)

def sourceGaussianARScalarSequence (d : ℕ) (i : Fin d)
    (ω : SourceGaussianARPath d) : ℕ → ℝ :=
  fun n => sourceGaussianARScalar d i n ω

theorem sourceGaussianARScalarSequence_measurable (d : ℕ) (i : Fin d) :
    Measurable (sourceGaussianARScalarSequence d i) := by
  apply measurable_pi_iff.2
  intro n
  exact sourceGaussianARScalar_measurable d i n

theorem sourceGaussianARCoordinateSequences_law (d : ℕ) :
    (sourceGaussianARLaw d).map
      (fun ω i => sourceGaussianARScalarSequence d i ω) =
      Measure.infinitePi (fun _ : Fin d =>
        Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) := by
  change (Measure.infinitePi (fun _ : ℕ => stdGaussian (SourceGaussianARState d))).map
      (fun ω i n => (ω n).ofLp i) = _
  calc
    _ = (Measure.infinitePi (fun _ : ℕ => stdGaussian (SourceGaussianARState d))).map
          (gaussianArrayToCoordinateSequences d ∘ gaussianArrayPairCoordinates d) := by
            exact Measure.map_congr (Filter.Eventually.of_forall fun ω => by
              funext i n
              rfl)
    _ = _ := by
      change (Measure.infinitePi
        (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
          (gaussianArrayToCoordinateSequences d ∘ gaussianArrayPairCoordinates d) = _
      rw [← Measure.map_map (by fun_prop) (sourceGaussianARPairCoordinates_measurable d),
        gaussianArrayPairCoordinates_law]
      exact gaussianArrayLaw_to_coordinateSequences d

theorem sourceGaussianARScalarSequences_independent (d : ℕ) :
    iIndepFun (fun i ω => sourceGaussianARScalarSequence d i ω)
      (sourceGaussianARLaw d) := by
  have hLaw := sourceGaussianARCoordinateSequences_law d
  have hMarginal (i : Fin d) :
      (sourceGaussianARLaw d).map (sourceGaussianARScalarSequence d i) =
        Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) := by
    calc
      _ = ((sourceGaussianARLaw d).map
          (fun ω j => sourceGaussianARScalarSequence d j ω)).map
            (fun f => f i) := by
              rw [Measure.map_map (by fun_prop)
                (measurable_pi_iff.2 fun j => sourceGaussianARScalarSequence_measurable d j)]
              rfl
      _ = _ := by rw [hLaw]; exact Measure.infinitePi_map_eval _ i
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i => sourceGaussianARScalarSequence_measurable d i)).2
  rw [hLaw]
  simp_rw [hMarginal]

theorem sourceGaussianARScalar_increments_iid (d : ℕ) (i : Fin d) :
    iIndepFun (sourceGaussianARScalar d i) (sourceGaussianARLaw d) := by
  have hFull' : iIndepFun (fun (p : ℕ × Fin d) (ω : SourceGaussianARPath d) =>
      (ω p.1).ofLp p.2) (sourceGaussianARLaw d) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun p => by fun_prop)).2
    change (Measure.infinitePi (fun _ : ℕ => stdGaussian (GaussianArrayState d))).map
      (fun (ω : SourceGaussianARPath d) (p : ℕ × Fin d) => (ω p.1).ofLp p.2) = _
    calc
      _ = Measure.infinitePi (fun _ : ℕ × Fin d => gaussianReal 0 1) := by
        rw [show (fun (ω : SourceGaussianARPath d) (p : ℕ × Fin d) =>
          (ω p.1).ofLp p.2) = gaussianArrayPairCoordinates d by rfl,
          gaussianArrayPairCoordinates_law]
      _ = Measure.infinitePi (fun p : ℕ × Fin d =>
          (sourceGaussianARLaw d).map (fun ω => (ω p.1).ofLp p.2)) := by
        congr 1
        funext p
        exact (sourceGaussianARScalar_hasLaw d p.2 p.1).map_eq.symm
  have hinj : Function.Injective (fun n : ℕ => (n, i)) := by
    intro a b h
    exact congrArg Prod.fst h
  change iIndepFun (fun (n : ℕ) (ω : SourceGaussianARPath d) => (ω n).ofLp i)
    (sourceGaussianARLaw d)
  exact hFull'.precomp hinj

theorem sourceGaussianARScalar_donsker (d : ℕ) (i : Fin d) :
    Tendsto
      (fun n => donskerTrajectoryLaw (sourceGaussianARLaw d)
        (sourceGaussianARScalar d i) (sourceGaussianARScalar_measurable d i) 1 n)
      atTop (𝓝 donskerWienerMeasure.toProbabilityMeasure) := by
  have h0 := sourceGaussianARScalar_hasLaw d i 0
  have hiid := sourceGaussianARScalar_increments_iid d i
  have heq (n : ℕ) := (sourceGaussianARScalar_hasLaw d i n).identDistrib h0
  have hL2 : MemLp (sourceGaussianARScalar d i 0) 2 (sourceGaussianARLaw d) :=
    h0.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hc : (∫ ω, sourceGaussianARScalar d i 0 ω ∂sourceGaussianARLaw d) = 0 := by
    rw [h0.integral_eq, integral_id_gaussianReal]
  have hvar : Var[sourceGaussianARScalar d i 0; sourceGaussianARLaw d] = 1 := by
    rw [h0.variance_eq, variance_id_gaussianReal]
    norm_num
  have hv : 0 < Var[sourceGaussianARScalar d i 0; sourceGaussianARLaw d] := by
    rw [hvar]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, hlim⟩ :=
    donsker_full_source_theorem (sourceGaussianARLaw d) (sourceGaussianARScalar d i)
      (sourceGaussianARScalar_measurable d i) hiid heq hL2 hc hv
  simpa [hvar] using hlim

def sourceGaussianARScalarDonskerPath (n : ℕ) (x : ℕ → ℝ) : C(ℝ≥0, ℝ) :=
  donskerPath (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) 1 n x

theorem sourceGaussianARScalarDonskerPath_measurable (n : ℕ) :
    Measurable (sourceGaussianARScalarDonskerPath n) := by
  apply donskerPath_measurable
  intro k
  exact measurable_pi_apply k

def sourceGaussianARCoordinatePath (d : ℕ) (i : Fin d) (n : ℕ)
    (ω : SourceGaussianARPath d) : C(ℝ≥0, ℝ) :=
  sourceGaussianARScalarDonskerPath n (sourceGaussianARScalarSequence d i ω)

theorem sourceGaussianARCoordinatePath_measurable (d : ℕ) (i : Fin d) (n : ℕ) :
    Measurable (sourceGaussianARCoordinatePath d i n) :=
  (sourceGaussianARScalarDonskerPath_measurable n).comp
    (sourceGaussianARScalarSequence_measurable d i)

def sourceGaussianARVectorPath (d : ℕ) (n : ℕ) (ω : SourceGaussianARPath d) :
    C(ℝ≥0, Fin d → ℝ) :=
  ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ)
    (fun i => sourceGaussianARCoordinatePath d i n ω)

theorem sourceGaussianARVectorPath_measurable (d : ℕ) (n : ℕ) :
    Measurable (sourceGaussianARVectorPath d n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_pi_iff.2
  intro i
  exact ContinuousMap.measurable_iff_eval.mp
    (sourceGaussianARCoordinatePath_measurable d i n) t

def sourceGaussianARVectorTrajectoryLaw (d : ℕ) (n : ℕ) :
    ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) :=
  ⟨(sourceGaussianARLaw d).map (sourceGaussianARVectorPath d n),
    (Measure.isProbabilityMeasure_map_iff
      (sourceGaussianARVectorPath_measurable d n).aemeasurable).mpr
      (sourceGaussianARLaw_isProbability d)⟩

def sourceGaussianARVectorWienerMeasure (d : ℕ) :
    ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) :=
  (ProbabilityMeasure.pi (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure)).map
    (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ))

theorem continuous_piEquiv_compactOpen (d : ℕ) :
    Continuous (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ)) := by
  apply ContinuousMap.continuous_compactOpen.mpr
  intro K hK U hU
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  let G := ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ) f
  have hG : MapsTo G K U := hf
  have hbox (z : K) : ∃ v : Fin d → Set ℝ,
      (∀ i, IsOpen (v i) ∧ G z i ∈ v i) ∧ univ.pi v ⊆ U :=
    (isOpen_pi_iff'.mp hU) (G z) (hG z.property)
  choose v hv hvs using hbox
  let O : K → Set ℝ≥0 := fun z => G ⁻¹' univ.pi (v z)
  have hOopen (z : K) : IsOpen (O z) :=
    G.continuous.isOpen_preimage _ (isOpen_set_pi finite_univ fun i _ => (hv z i).1)
  have hcover : (K : Set ℝ≥0) ⊆ ⋃ z : K, O z := by
    intro t ht
    refine Set.mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
    change G t ∈ univ.pi (v ⟨t, ht⟩)
    exact Set.mem_pi.2 fun i _ => (hv ⟨t, ht⟩ i).2
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover O hOopen hcover
  obtain ⟨L, hLcompact, hLsubset, hLcover⟩ :=
    hK.finite_compact_cover S O (fun z _ => hOopen z) hS
  let N : Set (Fin d → C(ℝ≥0, ℝ)) :=
    ⋂ z ∈ (S : Set K), univ.pi (fun i => {g | MapsTo g (L z) (v z i)})
  have hNopen : IsOpen N := by
    apply S.finite_toSet.isOpen_biInter
    intro z hz
    apply isOpen_set_pi finite_univ
    intro i hi
    exact ContinuousMap.isOpen_setOfPred_mapsTo (hLcompact z) (hv z i).1
  have hfN : f ∈ N := by
    simp only [N, Set.mem_iInter]
    intro z hz
    rw [Set.mem_univ_pi]
    intro i t ht
    have htO : t ∈ O z := hLsubset z ht
    change G t ∈ univ.pi (v z) at htO
    have hboxz : G t ∈ univ.pi (v z) := htO
    have hcoord := (Set.mem_univ_pi.mp hboxz) i
    simpa [G] using hcoord
  have hNsub : N ⊆ {g | MapsTo
      (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ) g) K U} := by
    intro g hg t ht
    have htL : t ∈ ⋃ z ∈ (S : Set K), L z := by
      change t ∈ ⋃ z ∈ S, L z
      rw [← hLcover]
      exact ht
    rcases Set.mem_iUnion.mp htL with ⟨z, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hzS, htL⟩
    simp only [N, Set.mem_iInter] at hg
    have hgz := hg z hzS
    have hboxg : (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ) g) t ∈ univ.pi (v z) := by
      rw [Set.mem_univ_pi]
      intro i
      have hgi := (Set.mem_univ_pi.mp hgz i)
      change MapsTo (g i) (L z) (v z i) at hgi
      exact hgi htL
    exact hvs z hboxg
  exact ⟨N, hNsub, hNopen, hfN⟩

theorem measurable_piEquiv (d : ℕ) :
    Measurable (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_pi_iff.2
  intro i
  have hi : Measurable
      (fun F : Fin d → C(ℝ≥0, ℝ) => F i) := measurable_pi_apply i
  have ht : Measurable (fun g : C(ℝ≥0, ℝ) => g t) :=
    ContinuousMap.measurable_eval t
  exact ht.comp hi

def sourceGaussianARScalarTrajectoryLaw (d : ℕ) (i : Fin d) (n : ℕ) :
    ProbabilityMeasure C(ℝ≥0, ℝ) :=
  donskerTrajectoryLaw (sourceGaussianARLaw d) (sourceGaussianARScalar d i)
    (sourceGaussianARScalar_measurable d i) 1 n

def sourceGaussianARCoordinatePathLaw (d : ℕ) (n : ℕ) :
    ProbabilityMeasure (Fin d → C(ℝ≥0, ℝ)) :=
  ProbabilityMeasure.pi (fun i => sourceGaussianARScalarTrajectoryLaw d i n)

theorem sourceGaussianARCoordinatePaths_law (d : ℕ) (n : ℕ) :
    (sourceGaussianARLaw d).map
      (fun ω i => sourceGaussianARCoordinatePath d i n ω) =
      (sourceGaussianARCoordinatePathLaw d n).toMeasure := by
  let P := sourceGaussianARLaw d
  let paths := fun i ω => sourceGaussianARCoordinatePath d i n ω
  have hpaths : iIndepFun paths P :=
    (sourceGaussianARScalarSequences_independent d).comp
      (fun _ => sourceGaussianARScalarDonskerPath n)
      (fun _ => sourceGaussianARScalarDonskerPath_measurable n)
  have hjoint := hpaths.map_fun_eq_infinitePi_map
    (fun i => sourceGaussianARCoordinatePath_measurable d i n)
  change P.map (fun ω i => sourceGaussianARCoordinatePath d i n ω) = _
  rw [hjoint, Measure.infinitePi_eq_pi]
  rfl

theorem sourceGaussianARVectorTrajectoryLaw_eq_map (d : ℕ) (n : ℕ) :
    (sourceGaussianARVectorTrajectoryLaw d n).toMeasure =
      ((sourceGaussianARCoordinatePathLaw d n).map
        (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ))).toMeasure := by
  let P := sourceGaussianARLaw d
  let paths := fun ω i => sourceGaussianARCoordinatePath d i n ω
  change P.map (sourceGaussianARVectorPath d n) = _
  calc
    _ = (P.map paths).map (ContinuousMap.piEquiv (ℝ≥0) (fun _ : Fin d => ℝ)) := by
      rw [Measure.map_map (measurable_piEquiv d)
        (measurable_pi_iff.2 fun i => sourceGaussianARCoordinatePath_measurable d i n)]
      apply Measure.map_congr (Filter.Eventually.of_forall fun ω => ?_)
      rfl
    _ = _ := by
      rw [sourceGaussianARCoordinatePaths_law]
      rfl

theorem sourceGaussianARCoordinatePaths_donsker (d : ℕ) :
    Tendsto (fun n => sourceGaussianARCoordinatePathLaw d n) atTop
      (𝓝 (ProbabilityMeasure.pi
        (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure))) := by
  have hcoord (i : Fin d) := sourceGaussianARScalar_donsker d i
  have hprod : Tendsto
      (fun n => ProbabilityMeasure.pi (fun i => sourceGaussianARScalarTrajectoryLaw d i n))
      atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure))) := by
    have hcoords : Tendsto
        (fun n i => sourceGaussianARScalarTrajectoryLaw d i n) atTop
        (𝓝 (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure)) :=
      tendsto_pi_nhds.mpr hcoord
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hcoords
  simpa [sourceGaussianARCoordinatePathLaw] using hprod

theorem sourceGaussianARVector_donsker (d : ℕ) :
    Tendsto (fun n => sourceGaussianARVectorTrajectoryLaw d n) atTop
      (𝓝 (sourceGaussianARVectorWienerMeasure d)) := by
  have hcoord (i : Fin d) := sourceGaussianARScalar_donsker d i
  have hprod : Tendsto
      (fun n => sourceGaussianARCoordinatePathLaw d n) atTop
      (𝓝 (ProbabilityMeasure.pi
        (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure))) := by
    have hcoords : Tendsto
        (fun n i => sourceGaussianARScalarTrajectoryLaw d i n) atTop
        (𝓝 (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure)) :=
      tendsto_pi_nhds.mpr hcoord
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hcoords
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => sourceGaussianARCoordinatePathLaw d n)
    (ProbabilityMeasure.pi (fun _ : Fin d => donskerWienerMeasure.toProbabilityMeasure))
    hprod (continuous_piEquiv_compactOpen d)
  apply hmap.congr'
  filter_upwards [] with n
  apply Subtype.ext
  exact (sourceGaussianARVectorTrajectoryLaw_eq_map d n).symm

end ProSto.Gaussian
