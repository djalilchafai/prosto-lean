import ProSto.Markov.ConstructCmCountableStateReduction
import Mathlib.Probability.Independence.InfinitePi

/-!
# The inverse-CDF recursion on a countable state space

Source: `ch-markov.tex`, theorem `construct-cm`, lines 1075–1097. After the
zero-padding reduction, this module uses the decoded samplers from
`ConstructCmCountableStateReduction` to define the E-valued recurrence on the
canonical iid-uniform product. It derives the finite-history transition
identity from independence of the fresh coordinate and then iterates it to
obtain every finite path law. The transfer to an arbitrary iid input sequence
is included at the end.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ProSto.Markov

noncomputable section

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The source recurrence on the canonical product of uniform intervals. -/
def constructCmEState
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (ω : UniformSequence) : ℕ → E
  | 0 => constructCmInitialSamplerOnE ν hν default (uniformCoordinate 0 ω)
  | n + 1 => constructCmTransitionSamplerOnE P hP default
      (constructCmEState ν hν P hP default ω n) (uniformCoordinate (n + 1) ω)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem constructCmEState_succ
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (ω : UniformSequence) (n : ℕ) :
    constructCmEState ν hν P hP default ω (n + 1) =
      constructCmTransitionSamplerOnE P hP default
        (constructCmEState ν hν P hP default ω n) (uniformCoordinate (n + 1) ω) := rfl

/-- The finite E-valued history through time `n`. -/
def constructCmEHistory
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) (ω : UniformSequence) : Fin (n + 1) → E :=
  fun i => constructCmEState ν hν P hP default ω i.val

/-- The finite-prefix recursion used to show that the current history only
uses the uniforms through time `n`. -/
noncomputable def constructCmEStateFromPrefix
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) : (n : ℕ) → (Fin (n + 1) → ↑unitInterval) → E
  | 0, u => constructCmInitialSamplerOnE ν hν default (u ⟨0, by omega⟩)
  | n + 1, u => constructCmTransitionSamplerOnE P hP default
      (constructCmEStateFromPrefix ν hν P hP default n
        (fun i => u ⟨i.val, by omega⟩))
      (u ⟨n + 1, by omega⟩)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem constructCmEState_eq_prefix
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) (ω : UniformSequence) :
    constructCmEState ν hν P hP default ω n =
      constructCmEStateFromPrefix ν hν P hP default n
        (fun i => uniformCoordinate i.val ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change constructCmTransitionSamplerOnE P hP default
        (constructCmEState ν hν P hP default ω n) (uniformCoordinate (n + 1) ω) =
        constructCmTransitionSamplerOnE P hP default
          (constructCmEStateFromPrefix ν hν P hP default n
            (fun i => uniformCoordinate i.val ω)) (uniformCoordinate (n + 1) ω)
      rw [ih]

/-- Measurability of the rowwise transition sampler as a joint function of
state and fresh uniform. -/
theorem measurable_constructCmTransitionSamplerOnE_joint
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (default : E) :
    Measurable (fun z : E × ↑unitInterval =>
      constructCmTransitionSamplerOnE P hP default z.1 z.2) := by
  classical
  apply measurable_to_countable'
  intro y
  have hfiber (x : E) : MeasurableSet
      {u : ↑unitInterval | constructCmTransitionSamplerOnE P hP default x u = y} := by
    have hmeas : Measurable (constructCmTransitionSamplerOnE P hP default x) := by
      have hdecode : Measurable (constructCmDecode default) := by
        apply measurable_to_countable'
        intro z
        exact MeasurableSpace.measurableSet_top
      have hsample : Measurable (inverseCdfSamplerOnUnitInterval
          (constructCmCodedMass (P x))
          (tsum_constructCmCodedMass_eq_one (P x) (hP x))) := by
        change Measurable (fun u : ↑unitInterval =>
          inverseCdfSamplerFromMass (constructCmCodedMass (P x))
            (tsum_constructCmCodedMass_eq_one (P x) (hP x)) u.val)
        exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
      change Measurable (constructCmDecode default ∘ _)
      exact hdecode.comp hsample
    exact (measurableSet_singleton y).preimage hmeas
  have hpreimage :
      {z : E × ↑unitInterval | constructCmTransitionSamplerOnE P hP default z.1 z.2 = y} =
        ⋃ x, ({x} : Set E) ×ˢ
          {u : ↑unitInterval | constructCmTransitionSamplerOnE P hP default x u = y} := by
    ext z
    simp [Set.mem_iUnion]
  change MeasurableSet
    {z : E × ↑unitInterval | constructCmTransitionSamplerOnE P hP default z.1 z.2 = y}
  rw [hpreimage]
  exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hfiber x)

/-- Every state in the canonical E-valued recursion is measurable. -/
theorem measurable_constructCmEState
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    Measurable (fun ω => constructCmEState ν hν P hP default ω n) := by
  induction n with
  | zero =>
      have hdecode : Measurable (constructCmDecode default) := by
        apply measurable_to_countable'
        intro z
        exact MeasurableSpace.measurableSet_top
      have hsample : Measurable (inverseCdfSamplerOnUnitInterval
          (constructCmCodedMass ν) (tsum_constructCmCodedMass_eq_one ν hν)) := by
        change Measurable (fun u : ↑unitInterval =>
          inverseCdfSamplerFromMass (constructCmCodedMass ν)
            (tsum_constructCmCodedMass_eq_one ν hν) u.val)
        exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
      change Measurable (constructCmDecode default ∘ _)
      exact hdecode.comp (hsample.comp (measurable_pi_apply 0))
  | succ n ih =>
      change Measurable ((fun z : E × ↑unitInterval =>
        constructCmTransitionSamplerOnE P hP default z.1 z.2) ∘
          (fun ω => (constructCmEState ν hν P hP default ω n,
            uniformCoordinate (n + 1) ω)))
      exact (measurable_constructCmTransitionSamplerOnE_joint P hP default).comp
        (Measurable.prod ih (measurable_pi_apply (n + 1)))

/-- Measurability of the entire finite history as a function of its finite
uniform prefix. -/
theorem measurable_constructCmEStateFromPrefix
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    Measurable (constructCmEStateFromPrefix ν hν P hP default n) := by
  induction n with
  | zero =>
      have hdecode : Measurable (constructCmDecode default) := by
        apply measurable_to_countable'
        intro z
        exact MeasurableSpace.measurableSet_top
      have hsample : Measurable (inverseCdfSamplerOnUnitInterval
          (constructCmCodedMass ν) (tsum_constructCmCodedMass_eq_one ν hν)) := by
        change Measurable (fun u : ↑unitInterval =>
          inverseCdfSamplerFromMass (constructCmCodedMass ν)
            (tsum_constructCmCodedMass_eq_one ν hν) u.val)
        exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
      change Measurable (constructCmDecode default ∘ _)
      exact hdecode.comp (hsample.comp
        (measurable_pi_apply (⟨0, by omega⟩ : Fin (0 + 1))))
  | succ n ih =>
      change Measurable ((fun z : E × ↑unitInterval =>
        constructCmTransitionSamplerOnE P hP default z.1 z.2) ∘
        (fun (u : Fin (n + 1 + 1) → ↑unitInterval) =>
          (constructCmEStateFromPrefix ν hν P hP default n
            (fun i => u ⟨i.val, by omega⟩), u ⟨n + 1, by omega⟩)))
      apply (measurable_constructCmTransitionSamplerOnE_joint P hP default).comp
      apply Measurable.prod
      · apply ih.comp
        apply measurable_pi_iff.mpr
        intro i
        exact measurable_pi_apply (⟨i.val, by omega⟩ : Fin (n + 1 + 1))
      · exact measurable_pi_apply (⟨n + 1, by omega⟩ : Fin (n + 1 + 1))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The whole history through `n` factors through the first `n+1`
uniform coordinates. -/
theorem constructCmEHistory_eq_prefix
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    (fun ω => constructCmEHistory ν hν P hP default n ω) =
      (fun ω => (fun i => constructCmEStateFromPrefix ν hν P hP default i.val
        (fun j => uniformCoordinate j.val ω))) := by
  funext ω i
  exact constructCmEState_eq_prefix ν hν P hP default i.val ω

/-- The fresh coordinate `Uₙ₊₁` is independent of the full E-valued history
through `n`, because that history is measurable with respect to the finite
prefix `U₀,…,Uₙ`. -/
theorem constructCmEHistory_indep_nextUniform
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    IndepFun (fun ω => constructCmEHistory ν hν P hP default n ω)
      (uniformCoordinate (n + 1)) uniformSequenceMeasure := by
  let historyOfPrefix : (Fin (n + 1) → ↑unitInterval) → Fin (n + 1) → E :=
    fun u i => constructCmEStateFromPrefix ν hν P hP default i.val
      (fun j => u ⟨j.val, by omega⟩)
  have hHistoryPrefixMeas : Measurable historyOfPrefix := by
    apply measurable_pi_iff.mpr
    intro i
    apply (measurable_constructCmEStateFromPrefix ν hν P hP default i.val).comp
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply (⟨j.val, by omega⟩ : Fin (n + 1))
  have hPrefixAndNext : IndepFun
      (fun ω (i : Finset.range (n + 1)) => uniformCoordinate i ω)
      (fun ω (i : ({n + 1} : Finset ℕ)) => uniformCoordinate i ω)
      uniformSequenceMeasure :=
    uniformCoordinates_iid.indepFun_finset (Finset.range (n + 1)) {n + 1}
      (Finset.disjoint_singleton_right.mpr (by simp))
      (fun i => measurable_pi_apply i)
  let historyFromRange : (Finset.range (n + 1) → ↑unitInterval) → Fin (n + 1) → E :=
    fun u i => constructCmEStateFromPrefix ν hν P hP default i.val
      (fun j => u ⟨j.val, Finset.mem_range.mpr (by omega)⟩)
  have hHistoryFromRangeMeas : Measurable historyFromRange := by
    apply measurable_pi_iff.mpr
    intro i
    apply (measurable_constructCmEStateFromPrefix ν hν P hP default i.val).comp
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply
      (⟨j.val, Finset.mem_range.mpr (by omega)⟩ : Finset.range (n + 1))
  have hComp := hPrefixAndNext.comp hHistoryFromRangeMeas
    (measurable_pi_apply ⟨n + 1, Finset.mem_singleton.mpr rfl⟩)
  have hHistoryEq : (fun ω => constructCmEHistory ν hν P hP default n ω) =
      historyFromRange ∘ (fun ω i => uniformCoordinate i ω) := by
    funext ω i
    change constructCmEState ν hν P hP default ω i.val = _
    rw [constructCmEState_eq_prefix]
    simp [historyFromRange]
  rw [hHistoryEq]
  change IndepFun (historyFromRange ∘ (fun ω i => uniformCoordinate i ω))
    (fun ω => ω (n + 1)) uniformSequenceMeasure
  exact hComp

/-- Measurability of the entire E-valued finite history. -/
theorem measurable_constructCmEHistory
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    Measurable (fun ω => constructCmEHistory ν hν P hP default n ω) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_constructCmEState ν hν P hP default i.val

/-- Appending one state to a finite history cylinder multiplies its mass by
the transition mass from the final state. -/
theorem constructCmEHistory_joint_transition_atom
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) (a : Fin (n + 1) → E) (y : E) :
    uniformSequenceMeasure
      {ω | constructCmEHistory ν hν P hP default n ω = a ∧
        constructCmEState ν hν P hP default ω (n + 1) = y} =
      (Measure.map (fun ω => constructCmEHistory ν hν P hP default n ω)
        uniformSequenceMeasure) {a} * P (a ⟨n, by omega⟩) y := by
  classical
  let H : UniformSequence → (Fin (n + 1) → E) :=
    fun ω => constructCmEHistory ν hν P hP default n ω
  let U : UniformSequence → ↑unitInterval := uniformCoordinate (n + 1)
  let x := a ⟨n, by omega⟩
  let gₓ : ↑unitInterval → E := constructCmTransitionSamplerOnE P hP default x
  have hIndep := constructCmEHistory_indep_nextUniform ν hν P hP default n
  have hHMeas : Measurable H := measurable_constructCmEHistory ν hν P hP default n
  have hUMeas : Measurable U := by
    change Measurable (fun ω : UniformSequence => ω (n + 1))
    exact measurable_pi_apply (n + 1)
  have hgMeas : Measurable gₓ := by
    have hdecode : Measurable (constructCmDecode default) := by
      apply measurable_to_countable'
      intro z
      exact MeasurableSpace.measurableSet_top
    have hsample : Measurable (inverseCdfSamplerOnUnitInterval
        (constructCmCodedMass (P x))
        (tsum_constructCmCodedMass_eq_one (P x) (hP x))) := by
      change Measurable (fun u : ↑unitInterval =>
        inverseCdfSamplerFromMass (constructCmCodedMass (P x))
          (tsum_constructCmCodedMass_eq_one (P x) (hP x)) u.val)
      exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
    exact hdecode.comp hsample
  have hFiber : MeasurableSet {u : ↑unitInterval | gₓ u = y} :=
    (measurableSet_singleton y).preimage hgMeas
  have hEvent : {ω | H ω = a ∧ constructCmEState ν hν P hP default ω (n + 1) = y} =
      H ⁻¹' {a} ∩ U ⁻¹' {u : ↑unitInterval | gₓ u = y} := by
    ext ω
    constructor
    · rintro ⟨hHist, hNext⟩
      refine ⟨hHist, ?_⟩
      rw [constructCmEState_succ] at hNext
      have hLast : constructCmEState ν hν P hP default ω n = x := by
        simpa [H, constructCmEHistory, x] using
          congrFun hHist (⟨n, by omega⟩ : Fin (n + 1))
      simpa [U, gₓ, x, hLast] using hNext
    · rintro ⟨hHist, hUniform⟩
      refine ⟨hHist, ?_⟩
      rw [constructCmEState_succ]
      have hLast : constructCmEState ν hν P hP default ω n = x := by
        simpa [H, constructCmEHistory, x] using
          congrFun hHist (⟨n, by omega⟩ : Fin (n + 1))
      simpa [U, gₓ, x, hLast] using hUniform
  have hRowMass : (volume : Measure ↑unitInterval)
      {u : ↑unitInterval | gₓ u = y} = P x y := by
    calc
      (volume : Measure ↑unitInterval) {u : ↑unitInterval | gₓ u = y} =
          (Measure.map gₓ volume) {y} := by
            rw [Measure.map_apply hgMeas (measurableSet_singleton y)]
            rfl
      _ = (Measure.sum (fun z => P x z • Measure.dirac z)) {y} := by
            rw [constructCmTransitionSamplerOnE_map_law P hP default x]
      _ = P x y := by
            rw [Measure.sum_apply _ (measurableSet_singleton y)]
            simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
            rw [tsum_eq_single y]
            · simp
            · intro z hzy
              simp [hzy]
  rw [hEvent, hIndep.measure_inter_preimage_eq_mul {a}
    {u : ↑unitInterval | gₓ u = y} (measurableSet_singleton a) hFiber]
  rw [← Measure.map_apply hHMeas (measurableSet_singleton a)]
  rw [← Measure.map_apply hUMeas hFiber, uniformCoordinate_map_law]
  rw [hRowMass]

/-- The path probability prescribed by the initial law and transition kernel. -/
noncomputable def constructCmEFinitePathWeight
    (ν : E → ℝ≥0∞) (P : E → E → ℝ≥0∞)
    (n : ℕ) (a : Fin (n + 1) → E) : ℝ≥0∞ :=
  ν (a ⟨0, by omega⟩) *
    ∏ i : Fin n, P (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)

/-- The initial state in the canonical E-valued recursion has law `ν`. -/
theorem constructCmEState_zero_map_law
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) :
    Measure.map (fun ω => constructCmEState ν hν P hP default ω 0)
      uniformSequenceMeasure = Measure.sum (fun x => ν x • Measure.dirac x) := by
  have hsampleMeas : Measurable (constructCmInitialSamplerOnE ν hν default) := by
    have hdecode : Measurable (constructCmDecode default) := by
      apply measurable_to_countable'
      intro x
      exact MeasurableSpace.measurableSet_top
    have hsampler : Measurable (inverseCdfSamplerOnUnitInterval
        (constructCmCodedMass ν) (tsum_constructCmCodedMass_eq_one ν hν)) := by
      change Measurable (fun u : ↑unitInterval =>
        inverseCdfSamplerFromMass (constructCmCodedMass ν)
          (tsum_constructCmCodedMass_eq_one ν hν) u.val)
      exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
    exact hdecode.comp hsampler
  change Measure.map (constructCmInitialSamplerOnE ν hν default ∘
    uniformCoordinate 0) uniformSequenceMeasure = _
  rw [← Measure.map_map hsampleMeas (measurable_pi_apply 0)]
  rw [uniformCoordinate_map_law]
  exact constructCmInitialSamplerOnE_map_law ν hν default

/-- Induction over history cylinders yields the finite-dimensional path law
for the E-valued recursion. -/
theorem constructCmEHistory_singleton_probability
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) (a : Fin (n + 1) → E) :
    uniformSequenceMeasure
      {ω | constructCmEHistory ν hν P hP default n ω = a} =
      constructCmEFinitePathWeight ν P n a := by
  classical
  induction n with
  | zero =>
      let x := a ⟨0, by omega⟩
      have hInitial := constructCmEState_zero_map_law ν hν P hP default
      have hInitialAtom :
          (Measure.map (fun ω => constructCmEState ν hν P hP default ω 0)
            uniformSequenceMeasure) {x} = ν x := by
        rw [hInitial, Measure.sum_apply _ (measurableSet_singleton x)]
        rw [tsum_eq_single x]
        · simp [Measure.smul_apply]
        · intro z hzx
          simp [hzx]
      have hEvent : {ω | constructCmEHistory ν hν P hP default 0 ω = a} =
          {ω | constructCmEState ν hν P hP default ω 0 = x} := by
        ext ω
        change (fun i : Fin 1 => constructCmEState ν hν P hP default ω i.val) = a ↔ _
        rw [funext_iff]
        constructor
        · intro h
          exact h 0
        · intro h i
          fin_cases i
          simpa [x] using h
      rw [hEvent]
      calc
        uniformSequenceMeasure {ω | constructCmEState ν hν P hP default ω 0 = x} =
            (Measure.map (fun ω => constructCmEState ν hν P hP default ω 0)
              uniformSequenceMeasure) {x} := by
                symm
                exact Measure.map_apply (measurable_constructCmEState ν hν P hP default 0)
                  (measurableSet_singleton x)
        _ = ν x := hInitialAtom
        _ = constructCmEFinitePathWeight ν P 0 a := by
              simp [constructCmEFinitePathWeight, x]
  | succ n ih =>
      let aPrev : Fin (n + 1) → E := fun i => a i.castSucc
      let y := a ⟨n + 1, by omega⟩
      have hEvent : {ω | constructCmEHistory ν hν P hP default (n + 1) ω = a} =
          {ω | constructCmEHistory ν hν P hP default n ω = aPrev ∧
            constructCmEState ν hν P hP default ω (n + 1) = y} := by
        ext ω
        change (fun i : Fin (n + 1 + 1) =>
          constructCmEState ν hν P hP default ω i.val) = a ↔
          ((fun i : Fin (n + 1) =>
            constructCmEState ν hν P hP default ω i.val) = aPrev ∧
            constructCmEState ν hν P hP default ω (n + 1) = y)
        rw [funext_iff, funext_iff]
        constructor
        · intro h
          constructor
          · intro i
            exact h i.castSucc
          · have hh := h (Fin.last (n + 1))
            have hLast : Fin.last (n + 1) =
                (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) := Fin.ext rfl
            simpa [y, hLast] using hh
        · intro h i
          refine Fin.lastCases ?_ ?_ i
          · have hLast : Fin.last (n + 1) =
                (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) := Fin.ext rfl
            rw [hLast]
            exact h.2
          · intro j
            exact h.1 j
      rw [hEvent, constructCmEHistory_joint_transition_atom ν hν P hP default n aPrev y]
      have hHistoryMeas : Measurable
          (fun ω => constructCmEHistory ν hν P hP default n ω) :=
        measurable_constructCmEHistory ν hν P hP default n
      calc
        (Measure.map (fun ω => constructCmEHistory ν hν P hP default n ω)
          uniformSequenceMeasure) {aPrev} * P (aPrev ⟨n, by omega⟩) y =
            uniformSequenceMeasure
              {ω | constructCmEHistory ν hν P hP default n ω = aPrev} *
              P (aPrev ⟨n, by omega⟩) y := by
                rw [Measure.map_apply hHistoryMeas (measurableSet_singleton aPrev)]
                rfl
        _ = constructCmEFinitePathWeight ν P n aPrev *
              P (aPrev ⟨n, by omega⟩) y := by rw [ih]
        _ = constructCmEFinitePathWeight ν P (n + 1) a := by
              unfold constructCmEFinitePathWeight
              conv_rhs => rw [Fin.prod_univ_castSucc]
              simp only [aPrev, y]
              ac_rfl

/-- The same E-valued recursion driven by a sequence of uniforms on an
arbitrary probability space. -/
noncomputable def constructCmEStateOnIid
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (U : ℕ → Ω → ↑unitInterval)
    (ω : Ω) (n : ℕ) : E :=
  constructCmEState ν hν P hP default (fun i => U i ω) n

/-- Finite-history probabilities for an E-valued recurrence do not depend on
the particular probability space carrying the iid uniforms. -/
theorem constructCmEHistoryOnIid_singleton_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (U : ℕ → Ω → ↑unitInterval)
    (hUmeas : ∀ i, Measurable (U i))
    (hUiid : iIndepFun U μ)
    (hUlaw : ∀ i, Measure.map (U i) μ = volume)
    (n : ℕ) (a : Fin (n + 1) → E) :
    μ {ω | (fun i => constructCmEStateOnIid ν hν P hP default U ω i.val) = a} =
      constructCmEFinitePathWeight ν P n a := by
  let sequenceMap : Ω → UniformSequence := fun ω i => U i ω
  have hSequenceMapMeas : Measurable sequenceMap := by
    apply measurable_pi_iff.mpr
    intro i
    exact hUmeas i
  have hJointLaw : Measure.map sequenceMap μ = uniformSequenceMeasure := by
    have h := hUiid.map_fun_eq_infinitePi_map hUmeas
    change Measure.map sequenceMap μ =
      Measure.infinitePi (fun i => Measure.map (U i) μ) at h
    unfold uniformSequenceMeasure
    calc
      Measure.map sequenceMap μ =
          Measure.infinitePi (fun i => Measure.map (U i) μ) := h
      _ = Measure.infinitePi (fun _ : ℕ => volume) := by
        rw [show (fun i : ℕ => Measure.map (U i) μ) = (fun _ => volume) by
          funext i
          exact hUlaw i]
  have hCanonicalEventMeas : MeasurableSet
      {z : UniformSequence | constructCmEHistory ν hν P hP default n z = a} := by
    exact (measurableSet_singleton a).preimage
      (measurable_constructCmEHistory ν hν P hP default n)
  have hEvent : {ω | (fun i => constructCmEStateOnIid ν hν P hP default U ω i.val) = a} =
      sequenceMap ⁻¹' {z : UniformSequence | constructCmEHistory ν hν P hP default n z = a} := by
    ext ω
    rfl
  rw [hEvent, ← Measure.map_apply hSequenceMapMeas hCanonicalEventMeas, hJointLaw]
  exact constructCmEHistory_singleton_probability ν hν P hP default n a

end

end ProSto.Markov
