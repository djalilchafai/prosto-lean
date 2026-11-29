import ProSto.Markov.ConstructCmFiniteDimensionalLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# The recursive construction for any iid uniform sequence

Source: `ch-markov.tex`, theorem `construct-cm`, lines 1075–1097. After the
finite-cylinder computation, the notes state that the same recursion works
for every iid sequence of uniform random variables. This module transfers the
canonical product-space cylinder formula to an arbitrary probability space
using the joint-law identity for independent coordinates.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ProSto.Markov

/-- The recursion on an arbitrary probability space, driven by a sequence of
uniform random variables. -/
noncomputable def constructCmStateOnIid
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (U : ℕ → Ω → ↑unitInterval) (ω : Ω) (n : ℕ) : ℕ :=
  constructCmState ν hν P hP (fun i => U i ω) n

/-- The finite state history of the recursion driven by `U`. -/
noncomputable def constructCmHistoryOnIid
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (U : ℕ → Ω → ↑unitInterval) (ω : Ω) (n : ℕ) : Fin (n + 1) → ℕ :=
  fun i => constructCmStateOnIid ν hν P hP U ω i.val

/-- The full finite path law is independent of the particular probability
space carrying the iid uniforms. -/
theorem constructCmHistoryOnIid_singleton_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : ℕ → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : ℕ → ℕ → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (U : ℕ → Ω → ↑unitInterval)
    (hUmeas : ∀ i, Measurable (U i))
    (hUiid : iIndepFun U μ)
    (hUlaw : ∀ i, Measure.map (U i) μ = volume)
    (n : ℕ) (a : Fin (n + 1) → ℕ) :
    μ {ω | constructCmHistoryOnIid ν hν P hP U ω n = a} =
      constructCmFinitePathWeight ν P n a := by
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
      {ω : UniformSequence | constructCmHistory ν hν P hP n ω = a} := by
    have hHistoryMeas : Measurable (fun ω : UniformSequence =>
        constructCmHistory ν hν P hP n ω) := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_constructCmState ν hν P hP i.val
    exact (measurableSet_singleton a).preimage hHistoryMeas
  have hEvent : {ω : Ω | constructCmHistoryOnIid ν hν P hP U ω n = a} =
      sequenceMap ⁻¹' {z : UniformSequence | constructCmHistory ν hν P hP n z = a} := by
    ext ω
    rfl
  rw [hEvent, ← Measure.map_apply hSequenceMapMeas hCanonicalEventMeas, hJointLaw]
  exact constructCmHistory_singleton_probability ν hν P hP n a

end ProSto.Markov
