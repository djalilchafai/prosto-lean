import ProSto.Markov.InverseCdfSamplerUniformLaw
import ProSto.Markov.AbsorptionIonescuTulceaPathLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The inverse-CDF recursive construction from iid uniforms

Source: `ch-markov.tex`, theorem `construct-cm`, lines 1075–1097. The notes
define `X₀=f(U₀)` and `Xₙ₊₁=g(Xₙ,Uₙ₊₁)`, with `f` and each row of `g` given by
the inverse-CDF sampler. This module constructs the driving iid sequence on
the infinite product of canonical uniform intervals and defines that exact
recursion. It proves the initial marginal, independence of each fresh uniform
from the entire finite state history, and the exact transition factor on every
finite-history cylinder. The induction assembling these cylinder identities
into the complete finite-dimensional path law is left as a separate step.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ProSto.Markov

/-- The sample space carrying a countable sequence of uniform random variables. -/
abbrev UniformSequence := ℕ → ↑unitInterval

/-- Product probability measure under which the coordinate variables are iid
uniform on `[0,1]`. -/
noncomputable def uniformSequenceMeasure : Measure UniformSequence :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval))

instance uniformSequenceMeasure_isProbability :
    IsProbabilityMeasure uniformSequenceMeasure := by
  unfold uniformSequenceMeasure
  infer_instance

/-- The `n`th uniform random variable on the product space. -/
def uniformCoordinate (n : ℕ) (ω : UniformSequence) : ↑unitInterval := ω n

/-- The coordinate uniforms are independent, as required in the source. -/
theorem uniformCoordinates_iid :
    iIndepFun uniformCoordinate uniformSequenceMeasure := by
  change iIndepFun (fun n ω => ω n) uniformSequenceMeasure
  exact iIndepFun_infinitePi (fun _ : ℕ => (measurable_id : Measurable fun u : ↑unitInterval => u))

/-- The initial inverse-CDF function, using the source endpoint convention in
`inverseCdfSamplerFromMass`. -/
noncomputable def constructCmInitialSampler
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1) (u : ↑unitInterval) : ℕ :=
  inverseCdfSamplerFromMass ν hν u.val

/-- The transition inverse-CDF function at state `x`, using the row
`P(x,·)` and its total-mass-one hypothesis. -/
noncomputable def constructCmTransitionSampler
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (x : ℕ) (u : ↑unitInterval) : ℕ :=
  inverseCdfSamplerFromMass (P x) (hP x) u.val

/-- The state-dependent transition sampler is measurable on the discrete state
space times the uniform interval. -/
theorem measurable_constructCmTransitionSamplerJoint
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) :
    Measurable (fun z : ℕ × ↑unitInterval =>
      constructCmTransitionSampler P hP z.1 z.2) := by
  apply measurable_to_countable'
  intro y
  have hfiber (x : ℕ) : MeasurableSet
      {u : ↑unitInterval | constructCmTransitionSampler P hP x u = y} := by
    have hmeas : Measurable (constructCmTransitionSampler P hP x) := by
      exact (measurable_inverseCdfSamplerFromMass (P x) (hP x)).comp
        measurable_subtype_coe
    exact (measurableSet_singleton y).preimage hmeas
  have hpreimage :
      {z : ℕ × ↑unitInterval | constructCmTransitionSampler P hP z.1 z.2 = y} =
        ⋃ x, ({x} : Set ℕ) ×ˢ
          {u : ↑unitInterval | constructCmTransitionSampler P hP x u = y} := by
    ext z
    simp [Set.mem_iUnion]
  change MeasurableSet
    {z : ℕ × ↑unitInterval | constructCmTransitionSampler P hP z.1 z.2 = y}
  rw [hpreimage]
  exact MeasurableSet.iUnion fun x =>
    (measurableSet_singleton x).prod (hfiber x)

/-- The source recurrence driven by the product sequence of uniforms. -/
noncomputable def constructCmState
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (ω : UniformSequence) : ℕ → ℕ
  | 0 => constructCmInitialSampler ν hν (uniformCoordinate 0 ω)
  | n + 1 => constructCmTransitionSampler P hP
      (constructCmState ν hν P hP ω n) (uniformCoordinate (n + 1) ω)

/-- Every state in the recursively generated process is measurable. -/
theorem measurable_constructCmState
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (n : ℕ) :
    Measurable (fun ω => constructCmState ν hν P hP ω n) := by
  induction n with
  | zero =>
      exact (measurable_inverseCdfSamplerFromMass ν hν).comp
        (measurable_subtype_coe.comp (measurable_pi_apply 0))
  | succ n ih =>
      change Measurable ((fun z : ℕ × ↑unitInterval =>
        constructCmTransitionSampler P hP z.1 z.2) ∘
          (fun ω => (constructCmState ν hν P hP ω n,
            uniformCoordinate (n + 1) ω)))
      exact (measurable_constructCmTransitionSamplerJoint P hP).comp
        (Measurable.prod ih (measurable_pi_apply (n + 1)))

/-- Every coordinate used by the recurrence has the uniform law. -/
theorem uniformCoordinate_map_law (n : ℕ) :
    Measure.map (uniformCoordinate n) uniformSequenceMeasure = volume := by
  change Measure.map (fun ω : UniformSequence => ω n) uniformSequenceMeasure = volume
  exact Measure.infinitePi_map_eval
    (fun _ : ℕ => (volume : Measure ↑unitInterval)) n

/-- The initial state has the prescribed law `ν`. -/
theorem constructCmState_zero_map_law
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) :
    Measure.map (fun ω => constructCmState ν hν P hP ω 0)
      uniformSequenceMeasure = inverseCdfMassLaw ν := by
  let initialSampler : ↑unitInterval → ℕ := fun u =>
    inverseCdfSamplerFromMass ν hν u.val
  have hsampler : Measurable initialSampler := by
    exact (measurable_inverseCdfSamplerFromMass ν hν).comp measurable_subtype_coe
  have hcoordMeas : Measurable (uniformCoordinate 0) := by
    change Measurable (fun ω : UniformSequence => ω 0)
    exact measurable_pi_apply 0
  change Measure.map (initialSampler ∘ (uniformCoordinate 0))
      uniformSequenceMeasure = _
  rw [← Measure.map_map hsampler hcoordMeas]
  rw [uniformCoordinate_map_law 0]
  change Measure.map (inverseCdfSamplerOnUnitInterval ν hν) volume = _
  exact map_inverseCdfSamplerOnUnitInterval_eq_massLaw ν hν

/-- At every fixed state `x`, one fresh uniform generates the transition row
`P(x,·)`, exactly as prescribed by the source's definition of `g`. -/
theorem constructCmTransitionSampler_map_law
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (x : ℕ) :
    Measure.map (constructCmTransitionSampler P hP x) (volume : Measure ↑unitInterval) =
      transitionRowMeasure P x := by
  change Measure.map (inverseCdfSamplerOnUnitInterval (P x) (hP x)) volume = _
  rw [map_inverseCdfSamplerOnUnitInterval_eq_massLaw (P x) (hP x)]
  rfl

/-- The recursive equation is the source's update rule at every time. -/
theorem constructCmState_succ
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (ω : UniformSequence) (n : ℕ) :
    constructCmState ν hν P hP ω (n + 1) =
      constructCmTransitionSampler P hP (constructCmState ν hν P hP ω n)
        (uniformCoordinate (n + 1) ω) := rfl

/-- A finite prefix of the driving sequence. -/
def constructCmUniformPrefix (n : ℕ) (ω : UniformSequence) :
    Fin (n + 1) → ↑unitInterval := fun i => uniformCoordinate i.val ω

/-- The deterministic recursion evaluated on a finite prefix only. -/
noncomputable def constructCmStateFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) :
    (n : ℕ) → (Fin (n + 1) → ↑unitInterval) → ℕ
  | 0, u => constructCmInitialSampler ν hν (u ⟨0, by omega⟩)
  | n + 1, u => constructCmTransitionSampler P hP
      (constructCmStateFromPrefix ν hν P hP n
        (fun i => u ⟨i.val, by omega⟩))
      (u ⟨n + 1, by omega⟩)

/-- Measurability of the state computed from a finite uniform prefix. -/
theorem measurable_constructCmStateFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (n : ℕ) :
    Measurable (constructCmStateFromPrefix ν hν P hP n) := by
  induction n with
  | zero =>
      exact (measurable_inverseCdfSamplerFromMass ν hν).comp
        (measurable_subtype_coe.comp (measurable_pi_apply
          (⟨0, by omega⟩ : Fin 1)))
  | succ n ih =>
      let restrictPrefix : (Fin (n + 2) → ↑unitInterval) →
          (Fin (n + 1) → ↑unitInterval) := fun u i =>
            u ⟨i.val, by omega⟩
      have hRestrict : Measurable restrictPrefix := by
        apply measurable_pi_iff.mpr
        intro i
        exact measurable_pi_apply (⟨i.val, by omega⟩ : Fin (n + 2))
      change Measurable ((fun z : ℕ × ↑unitInterval =>
        constructCmTransitionSampler P hP z.1 z.2) ∘
          (fun u => (constructCmStateFromPrefix ν hν P hP n
            (restrictPrefix u), u ⟨n + 1, by omega⟩)))
      exact (measurable_constructCmTransitionSamplerJoint P hP).comp
        (Measurable.prod (ih.comp hRestrict)
          (measurable_pi_apply (⟨n + 1, by omega⟩ : Fin (n + 2))))

/-- The recursion at time `n` is a function of exactly the coordinates through
`n`; this is the independence-from-the-next-uniform interface. -/
theorem constructCmState_eq_stateFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) (ω : UniformSequence) :
    constructCmState ν hν P hP ω n =
      constructCmStateFromPrefix ν hν P hP n
        (constructCmUniformPrefix n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change constructCmTransitionSampler P hP (constructCmState ν hν P hP ω n)
        (uniformCoordinate (n + 1) ω) =
        constructCmTransitionSampler P hP
          (constructCmStateFromPrefix ν hν P hP n
            (constructCmUniformPrefix n ω))
          (uniformCoordinate (n + 1) ω)
      rw [ih]

/-- The fresh coordinate `Uₙ₊₁` is independent of the state `Xₙ`: the latter
is measurable with respect to the finite prefix `U₀,…,Uₙ`. -/
theorem constructCmState_indep_nextUniform
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (n : ℕ) :
    IndepFun (fun ω => constructCmState ν hν P hP ω n)
      (uniformCoordinate (n + 1)) uniformSequenceMeasure := by
  let stateOfPrefix : (Fin (n + 1) → ↑unitInterval) → ℕ :=
    constructCmStateFromPrefix ν hν P hP n
  have hStatePrefixMeas : Measurable stateOfPrefix := by
    exact measurable_constructCmStateFromPrefix ν hν P hP n
  have hPrefixAndNext : IndepFun
      (fun ω (i : Finset.range (n + 1)) => uniformCoordinate i ω)
      (fun ω (i : ({n + 1} : Finset ℕ)) => uniformCoordinate i ω)
      uniformSequenceMeasure :=
    uniformCoordinates_iid.indepFun_finset (Finset.range (n + 1)) {n + 1}
      (Finset.disjoint_singleton_right.mpr (by simp))
      (fun i => measurable_pi_apply i)
  let stateFromRange : (Finset.range (n + 1) → ↑unitInterval) → ℕ := fun u =>
    stateOfPrefix (fun i => u ⟨i.val, Finset.mem_range.mpr i.2⟩)
  have hStateFromRangeMeas : Measurable stateFromRange := by
    apply hStatePrefixMeas.comp
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply
      (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range (n + 1))
  have hComp := hPrefixAndNext.comp hStateFromRangeMeas
    (measurable_pi_apply ⟨n + 1, Finset.mem_singleton.mpr rfl⟩)
  have hStateEq : (fun ω => constructCmState ν hν P hP ω n) =
      stateFromRange ∘ (fun ω i => uniformCoordinate i ω) := by
    funext ω
    rw [constructCmState_eq_stateFromPrefix]
    change stateOfPrefix (fun i : Fin (n + 1) => uniformCoordinate i.val ω) = _
    congr 1
  rw [show (fun ω => constructCmState ν hν P hP ω n) =
      stateFromRange ∘ (fun ω i => uniformCoordinate i ω) from hStateEq]
  change IndepFun (stateFromRange ∘ (fun ω i => uniformCoordinate i ω))
    (fun ω => ω (n + 1)) uniformSequenceMeasure
  exact hComp

/-- The finite history through time `n`. -/
noncomputable def constructCmHistory
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) (ω : UniformSequence) : Fin (n + 1) → ℕ :=
  fun i => constructCmState ν hν P hP ω i.val

/-- The finite history is computed directly from a finite uniform prefix. -/
noncomputable def constructCmHistoryFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) (u : Fin (n + 1) → ↑unitInterval) : Fin (n + 1) → ℕ :=
  fun i => constructCmStateFromPrefix ν hν P hP i.val
    (fun j => u ⟨j.val, by omega⟩)

/-- Measurability of the whole finite state history as a function of the
finite uniform prefix. -/
theorem measurable_constructCmHistoryFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) : Measurable (constructCmHistoryFromPrefix ν hν P hP n) := by
  apply measurable_pi_iff.mpr
  intro i
  apply (measurable_constructCmStateFromPrefix ν hν P hP i.val).comp
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_pi_apply (⟨j.val, by omega⟩ : Fin (n + 1))

/-- The full finite history depends only on `U₀,…,Uₙ`. -/
theorem constructCmHistory_eq_historyFromPrefix
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) :
    (fun ω => constructCmHistory ν hν P hP n ω) =
      (fun ω => constructCmHistoryFromPrefix ν hν P hP n
        (constructCmUniformPrefix n ω)) := by
  funext ω i
  change constructCmState ν hν P hP ω i.val =
    constructCmStateFromPrefix ν hν P hP i.val
      (fun j => uniformCoordinate j.val ω)
  exact constructCmState_eq_stateFromPrefix ν hν P hP i.val ω

/-- The fresh uniform is independent of the entire finite state history, not
only of its last state. -/
theorem constructCmHistory_indep_nextUniform
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (n : ℕ) :
    IndepFun (fun ω => constructCmHistory ν hν P hP n ω)
      (uniformCoordinate (n + 1)) uniformSequenceMeasure := by
  let stateOfPrefix := constructCmHistoryFromPrefix ν hν P hP n
  have hStatePrefixMeas := measurable_constructCmHistoryFromPrefix ν hν P hP n
  have hPrefixAndNext : IndepFun
      (fun ω (i : Finset.range (n + 1)) => uniformCoordinate i ω)
      (fun ω (i : ({n + 1} : Finset ℕ)) => uniformCoordinate i ω)
      uniformSequenceMeasure :=
    uniformCoordinates_iid.indepFun_finset (Finset.range (n + 1)) {n + 1}
      (Finset.disjoint_singleton_right.mpr (by simp))
      (fun i => measurable_pi_apply i)
  let historyFromRange : (Finset.range (n + 1) → ↑unitInterval) →
      (Fin (n + 1) → ℕ) := fun u =>
    stateOfPrefix (fun i => u ⟨i.val, Finset.mem_range.mpr i.2⟩)
  have hHistoryFromRangeMeas : Measurable historyFromRange := by
    apply hStatePrefixMeas.comp
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply
      (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range (n + 1))
  have hComp := hPrefixAndNext.comp hHistoryFromRangeMeas
    (measurable_pi_apply ⟨n + 1, Finset.mem_singleton.mpr rfl⟩)
  have hHistoryEq : (fun ω => constructCmHistory ν hν P hP n ω) =
      historyFromRange ∘ (fun ω i => uniformCoordinate i ω) := by
    funext ω i
    change constructCmState ν hν P hP ω i.val = _
    rw [constructCmState_eq_stateFromPrefix]
    congr 1
  rw [hHistoryEq]
  change IndepFun (historyFromRange ∘ (fun ω i => uniformCoordinate i ω))
    (fun ω => ω (n + 1)) uniformSequenceMeasure
  exact hComp

/-- The one-step joint law of successive states factors through the state
`x` and the source transition mass `P(x,y)`. This is the finite-state
transition identity obtained from independence of the fresh uniform. -/
theorem constructCmState_joint_transition_atom
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n x y : ℕ) :
    uniformSequenceMeasure
      {ω | constructCmState ν hν P hP ω n = x ∧
        constructCmState ν hν P hP ω (n + 1) = y} =
      (Measure.map (fun ω => constructCmState ν hν P hP ω n)
        uniformSequenceMeasure) {x} * P x y := by
  let X : UniformSequence → ℕ := fun ω => constructCmState ν hν P hP ω n
  let U : UniformSequence → ↑unitInterval := uniformCoordinate (n + 1)
  let gₓ : ↑unitInterval → ℕ := constructCmTransitionSampler P hP x
  have hIndep := constructCmState_indep_nextUniform ν hν P hP n
  have hXMeas : Measurable X := measurable_constructCmState ν hν P hP n
  have hUMeas : Measurable U := by
    change Measurable (fun ω : UniformSequence => ω (n + 1))
    exact measurable_pi_apply (n + 1)
  have hgMeas : Measurable gₓ := by
    exact (measurable_inverseCdfSamplerFromMass (P x) (hP x)).comp
      measurable_subtype_coe
  have hFiber : MeasurableSet {u : ↑unitInterval | gₓ u = y} :=
    (measurableSet_singleton y).preimage hgMeas
  have hEvent : {ω | X ω = x ∧ constructCmState ν hν P hP ω (n + 1) = y} =
      X ⁻¹' {x} ∩ U ⁻¹' {u : ↑unitInterval | gₓ u = y} := by
    ext ω
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      rw [constructCmState_succ] at hy
      simpa [X, U, gₓ, hx] using hy
    · rintro ⟨hx, hu⟩
      refine ⟨hx, ?_⟩
      rw [constructCmState_succ]
      change constructCmState ν hν P hP ω n = x at hx
      simpa [U, gₓ, hx] using hu
  have hRowMass :
      (volume : Measure ↑unitInterval) {u : ↑unitInterval | gₓ u = y} = P x y := by
    calc
      (volume : Measure ↑unitInterval) {u : ↑unitInterval | gₓ u = y} =
          (Measure.map gₓ volume) {y} := by
            rw [Measure.map_apply hgMeas (measurableSet_singleton y)]
            rfl
      _ = (transitionRowMeasure P x) {y} := by
        rw [show gₓ = constructCmTransitionSampler P hP x from rfl,
          constructCmTransitionSampler_map_law P hP x]
      _ = P x y := by
        rw [transitionRowMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
        simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
        rw [tsum_eq_single y]
        · simp
        · intro z hzy
          simp [hzy]
  rw [hEvent, hIndep.measure_inter_preimage_eq_mul {x}
    {u : ↑unitInterval | gₓ u = y} (measurableSet_singleton x) hFiber]
  rw [← Measure.map_apply hXMeas (measurableSet_singleton x)]
  rw [← Measure.map_apply hUMeas hFiber, uniformCoordinate_map_law]
  rw [hRowMass]

/-- For every finite history cylinder, adjoining the next state multiplies
its probability by the transition mass from the last state in that history.
This is the source finite-dimensional Markov transition identity. -/
theorem constructCmHistory_joint_transition_atom
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (n : ℕ) (a : Fin (n + 1) → ℕ) (y : ℕ) :
    uniformSequenceMeasure
      {ω | constructCmHistory ν hν P hP n ω = a ∧
        constructCmState ν hν P hP ω (n + 1) = y} =
      (Measure.map (fun ω => constructCmHistory ν hν P hP n ω)
        uniformSequenceMeasure) {a} * P (a ⟨n, by omega⟩) y := by
  let H : UniformSequence → (Fin (n + 1) → ℕ) :=
    fun ω => constructCmHistory ν hν P hP n ω
  let U : UniformSequence → ↑unitInterval := uniformCoordinate (n + 1)
  let x := a ⟨n, by omega⟩
  let gₓ : ↑unitInterval → ℕ := constructCmTransitionSampler P hP x
  have hIndep := constructCmHistory_indep_nextUniform ν hν P hP n
  have hHMeas : Measurable H := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_constructCmState ν hν P hP i.val
  have hUMeas : Measurable U := by
    change Measurable (fun ω : UniformSequence => ω (n + 1))
    exact measurable_pi_apply (n + 1)
  have hgMeas : Measurable gₓ := by
    exact (measurable_inverseCdfSamplerFromMass (P x) (hP x)).comp
      measurable_subtype_coe
  have hFiber : MeasurableSet {u : ↑unitInterval | gₓ u = y} :=
    (measurableSet_singleton y).preimage hgMeas
  have hEvent : {ω | H ω = a ∧ constructCmState ν hν P hP ω (n + 1) = y} =
      H ⁻¹' {a} ∩ U ⁻¹' {u : ↑unitInterval | gₓ u = y} := by
    ext ω
    constructor
    · rintro ⟨hHist, hNext⟩
      refine ⟨hHist, ?_⟩
      rw [constructCmState_succ] at hNext
      have hLast : constructCmState ν hν P hP ω n = x := by
        simpa [H, constructCmHistory, x] using congrFun hHist ⟨n, by omega⟩
      simpa [U, gₓ, x, hLast] using hNext
    · rintro ⟨hHist, hUniform⟩
      refine ⟨hHist, ?_⟩
      rw [constructCmState_succ]
      have hLast : constructCmState ν hν P hP ω n = x := by
        simpa [H, constructCmHistory, x] using congrFun hHist ⟨n, by omega⟩
      simpa [U, gₓ, x, hLast] using hUniform
  have hRowMass :
      (volume : Measure ↑unitInterval) {u : ↑unitInterval | gₓ u = y} = P x y := by
    calc
      (volume : Measure ↑unitInterval) {u : ↑unitInterval | gₓ u = y} =
          (Measure.map gₓ volume) {y} := by
            rw [Measure.map_apply hgMeas (measurableSet_singleton y)]
            rfl
      _ = (transitionRowMeasure P x) {y} := by
        rw [show gₓ = constructCmTransitionSampler P hP x from rfl,
          constructCmTransitionSampler_map_law P hP x]
      _ = P x y := by
        rw [transitionRowMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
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

end ProSto.Markov
