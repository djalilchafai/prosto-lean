import ProSto.Markov.ConstructCmGeneralSpaceAllStoppingTimes
import ProSto.Markov.ConstructCmGeneralSpaceShiftMeasurable
import ProSto.Markov.ConstructCmFirstReturnSuffixImagePrefix
import ProSto.Markov.ConstructCmPrefixToFiniteCoordinateMarginal
import ProSto.Markov.ConstructCmFiniteDimensionalLawExt

/-!
# The shifted path law on a general process space

Source: `ch-markov.tex:634–649`. Starting from the finite-time sum, this file
forms the random shifted path, proves its stopped-endpoint restriction is
measurable, computes every shifted prefix atom, and extends equality to the
full path law by finite-dimensional marginals and the cylinder π-system.
The original path-law equality with `construct-cm` remains an explicit input;
no Markov property is assumed in this transport step.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

local instance : DecidableEq E := Classical.decEq E

/-- The event that T is finite and the process is at x at time T, expressed
as its disjoint union over finite stopping-time fibers. -/
def generalPathFiniteStoppedEndpoint (X : Ω → ℕ → E)
    (T : Ω → WithTop ℕ) (x : E) : Set Ω :=
  ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ) ∧ X ω t = x}

/-- The stopped past restricted to the finite endpoint event. -/
def generalPathStoppedAtEndpoint (X : Ω → ℕ → E)
    (T : Ω → WithTop ℕ) (A : Set Ω) (x : E) : Set Ω :=
  A ∩ generalPathFiniteStoppedEndpoint X T x

/-- If the stopped past is already restricted to endpoint x, its endpoint
slice for y is itself when y=x and empty otherwise. -/
theorem generalPathStoppedEndpointEvent_eq
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω) (x y : E) :
    generalPathStoppedEndpointEvent X T
      (generalPathStoppedAtEndpoint X T A x) y =
      if y = x then generalPathStoppedAtEndpoint X T A x else ∅ := by
  classical
  ext ω
  by_cases hyx : y = x
  · rw [ite_eq_left hyx]
    constructor
    · intro hEvent
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hEvent
      exact ht.1.1
    · intro hω
      have hHω : ω ∈ generalPathStoppedAtEndpoint X T A x := hω
      rcases hHω with ⟨hAω, hEnd⟩
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hEnd
      exact Set.mem_iUnion.mpr ⟨t,
        ⟨⟨⟨hAω, hEnd⟩, ht.1⟩, by simpa [hyx] using ht.2⟩⟩
  · rw [ite_eq_right hyx]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hEvent
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hEvent
    rcases ht with ⟨⟨hHω, hTimeMem⟩, hY⟩
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hHω.2
    change T ω = (t : WithTop ℕ) at hTimeMem
    have hTime : T ω = (t : WithTop ℕ) := hTimeMem
    have htuTop : (t : WithTop ℕ) = (u : WithTop ℕ) := hTime.symm.trans hu.1
    have htu : t = u := WithTop.coe_injective htuTop
    subst u
    exact hyx (hY.symm.trans hu.2)

/-- Coordinate `{X_t=x}` is measurable in the natural filtration at time t. -/
private theorem measurableSet_generalPathCoordinate_eq_at_time
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (t : ℕ) (x : E) :
    MeasurableSet[generalPathNaturalFiltration X hX t] {ω | X ω t = x} := by
  change MeasurableSet[MeasurableSpace.comap (generalPathPrefix X t) MeasurableSpace.pi]
    {ω | X ω t = x}
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{a : Fin (t + 1) → E | a (Fin.last t) = x}, ?_, ?_⟩
  · exact (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last t))
  · ext ω
    simp [generalPathPrefix]

/-- At a finite horizon, the stopped-endpoint event is the union of the
fibers `{T=t,X_t=x}` for times t no larger than the horizon. -/
theorem generalPathFiniteStoppedEndpoint_inter_le_eq_iUnion
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (x : E) (i : ℕ) :
    generalPathFiniteStoppedEndpoint X T x ∩ {ω | T ω ≤ (i : WithTop ℕ)} =
      ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ) ∧ X ω t = x ∧ t ≤ i} := by
  classical
  ext ω
  constructor
  · rintro ⟨hTop, hle⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hTop
    rcases ht with ⟨hT, hx⟩
    have hti : t ≤ i := by
      have hle' : (t : WithTop ℕ) ≤ (i : WithTop ℕ) := by simpa [hT] using hle
      exact WithTop.coe_le_coe.mp hle'
    exact Set.mem_iUnion.mpr ⟨t, ⟨hT, hx, hti⟩⟩
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    rcases ht with ⟨hT, hx, hti⟩
    refine ⟨Set.mem_iUnion.mpr ⟨t, ⟨hT, hx⟩⟩, ?_⟩
    change T ω ≤ (i : WithTop ℕ)
    rw [hT]
    exact_mod_cast hti

/-- The finite stopped-endpoint event is measurable in the stopped sigma
algebra: on every `{T≤i}` it is a finite union of `{T=t,X_t=x}` for `t≤i`. -/
theorem measurableSet_generalPathFiniteStoppedEndpoint
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hX) T) (x : E) :
    MeasurableSet[hT.measurableSpace] (generalPathFiniteStoppedEndpoint X T x) := by
  classical
  change MeasurableSet[⨆ n, generalPathNaturalFiltration X hX n]
      (generalPathFiniteStoppedEndpoint X T x) ∧
    ∀ i, MeasurableSet[generalPathNaturalFiltration X hX i]
      (generalPathFiniteStoppedEndpoint X T x ∩ {ω | T ω ≤ (i : WithTop ℕ)})
  constructor
  · apply MeasurableSet.iUnion
    intro t
    exact le_iSup (fun n => generalPathNaturalFiltration X hX n) t _
      ((hT.measurableSet_eq t).inter
        (measurableSet_generalPathCoordinate_eq_at_time X hX t x))
  · intro i
    rw [generalPathFiniteStoppedEndpoint_inter_le_eq_iUnion]
    apply MeasurableSet.iUnion
    intro t
    by_cases hti : t ≤ i
    · have hTime := (generalPathNaturalFiltration X hX).mono hti _
        (hT.measurableSet_eq t)
      have hCoord := (generalPathNaturalFiltration X hX).mono hti _
        (measurableSet_generalPathCoordinate_eq_at_time X hX t x)
      have hEq : {ω | T ω = (t : WithTop ℕ) ∧ X ω t = x ∧ t ≤ i} =
          {ω | T ω = (t : WithTop ℕ)} ∩ {ω | X ω t = x} := by
        ext ω
        simp [hti]
      rw [hEq]
      exact hTime.inter hCoord
    · have hEmpty : {ω | T ω = (t : WithTop ℕ) ∧ X ω t = x ∧ t ≤ i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hti'⟩
        exact hti hti'
      rw [hEmpty]
      exact @MeasurableSet.empty Ω (generalPathNaturalFiltration X hX i)

/-- The endpoint-restricted stopped past remains measurable at T. -/
theorem measurableSet_generalPathStoppedAtEndpoint
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hX) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (x : E) :
    MeasurableSet[hT.measurableSpace] (generalPathStoppedAtEndpoint X T A x) :=
  hA.inter (measurableSet_generalPathFiniteStoppedEndpoint X hX T hT x)

/-- The stopped shift event on the general space is the union of the fixed-t
suffix slices used by the source proof. -/
private theorem generalPathStoppedShiftPrefix_slice_eq
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω)
    (hFinite : ∀ ω, ω ∈ A → T ω ≠ ⊤)
    (n : ℕ) (b : Fin (n + 1) → E) (default : E) :
    (generalPathRandomTimeShift X T default) ⁻¹' constructCmPrefixAtom n b ∩ A =
      generalPathStoppedSuffixEvent X T A n b := by
  classical
  ext ω
  constructor
  · rintro ⟨hPrefix, hA⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hFinite ω hA)
    have hTime : T ω = (t : WithTop ℕ) := ht.symm
    have hSuffix : generalPathSuffixSegment X t n ω = b := by
      funext j
      have hj := hPrefix j
      change generalPathSuffixSegment X t n ω j = b j
      have hEval : generalPathRandomTimeShift X T default ω j.val =
          X ω (t + j.val) := by
        simp [generalPathRandomTimeShift, hTime]
      exact hEval.symm.trans (by simpa [generalPathSuffixSegment] using hj)
    exact Set.mem_iUnion.mpr ⟨t, ⟨⟨hA, hTime⟩, hSuffix⟩⟩
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    rcases ht with ⟨⟨hA, hTime⟩, hSuffix⟩
    change T ω = (t : WithTop ℕ) at hTime
    refine ⟨?_, hA⟩
    intro j
    have hj := congrFun hSuffix j
    have hEval : generalPathRandomTimeShift X T default ω j.val =
        X ω (t + j.val) := by
      simp [generalPathRandomTimeShift, hTime]
    exact hEval.trans (by simpa [generalPathSuffixSegment] using hj)

/-- The stopped shifted image measure has the source prefix-atom mass: the
mass of the stopped endpoint event times the finite transition weight. -/
theorem generalPathStoppedShift_prefixAtom
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) (μpath : Measure (ℕ → E))
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ) (b : Fin (n + 1) → E) :
    (Measure.map (generalPathRandomTimeShift X T default)
      (μ.restrict (generalPathStoppedAtEndpoint X T A x)))
      (constructCmPrefixAtom n b) =
    μ (generalPathStoppedAtEndpoint X T A x) *
      constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b := by
  classical
  let H := generalPathStoppedAtEndpoint X T A x
  let shift := generalPathRandomTimeShift X T default
  let δlaw := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default
  have hH : MeasurableSet[hT.measurableSpace] H :=
    measurableSet_generalPathStoppedAtEndpoint X hXcoord T hT A hA x
  have hHmeas : MeasurableSet H := hT.measurableSpace_le _ hH
  have hShift : Measurable shift := measurable_generalPathRandomTimeShift X hXcoord T hT default
  have hPrefixMeas : MeasurableSet (constructCmPrefixAtom n b) := by
    have hSet : constructCmPrefixAtom n b =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {b} := by
      ext ω
      simp only [constructCmPrefixAtom,
        ProSto.Poisson.nonExplosionPathPrefixE, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext j
        exact h j
      · intro h j
        exact congrFun h j
    rw [hSet]
    exact (measurableSet_singleton b).preimage
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n)
  have hShiftSlice : shift ⁻¹' constructCmPrefixAtom n b ∩ H =
      generalPathStoppedSuffixEvent X T H n b := by
    have hFinite : ∀ ω, ω ∈ H → T ω ≠ ⊤ := by
      intro ω hω
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω.2
      rw [ht.1]
      exact WithTop.coe_ne_top
    simpa [H, shift] using
      generalPathStoppedShiftPrefix_slice_eq X T H hFinite n b default
  have hImage :
      (Measure.map shift (μ.restrict H)) (constructCmPrefixAtom n b) =
        μ H * constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b := by
    calc
      (Measure.map shift (μ.restrict H)) (constructCmPrefixAtom n b) =
          μ (shift ⁻¹' constructCmPrefixAtom n b ∩ H) := by
        rw [Measure.map_apply hShift hPrefixMeas]
        rw [Measure.restrict_apply (hPrefixMeas.preimage hShift)]
      _ = μ (generalPathStoppedSuffixEvent X T H n b) := by rw [hShiftSlice]
      _ = μ (generalPathStoppedEndpointEvent X T H (b 0)) *
          (∏ j : Fin n, K (b ⟨j.val, by omega⟩)
            (b ⟨j.val + 1, by omega⟩)) :=
        generalPathStopped_suffixCylinder_sum X hXcoord hX μ μpath ν hν K hK
          default hLaw hPathLaw T hT H hH n b
      _ = μ H * constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b := by
        rw [generalPathStoppedEndpointEvent_eq X T A x (b 0)]
        by_cases hbx : b 0 = x
        · simp [hbx, H, generalPathStoppedAtEndpoint,
            constructCmEFinitePathWeight, constructCmPointInitialLaw]
        · simp [hbx, H, generalPathStoppedAtEndpoint,
            constructCmEFinitePathWeight, constructCmPointInitialLaw]
  simpa [H] using hImage

end ProSto.Markov
