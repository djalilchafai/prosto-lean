import ProSto.Markov.ConstructCmFiniteDimensionalLaw
import Mathlib.Logic.Encodable.Basic

/-!
# Padding a countable state space by zero masses

Source: `ch-markov.tex`, proof of theorem `construct-cm`, lines 1087–1097.
The text first reduces to `E = ℕ` by adding zero masses. This module makes
that reduction explicit: a countable state space is identified with the range
of an encoding in `ℕ`, and masses and transition rows are extended by zero
outside that range. Unused natural states receive a harmless stochastic row.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

noncomputable section

variable {E : Type*} [Countable E]

local instance : Encodable E := Encodable.ofCountable E

/-- The natural codes actually used by the state space. -/
def constructCmCodeEquiv : E ≃ Set.range (Encodable.encode : E → ℕ) :=
  Equiv.ofInjective _ Encodable.encode_injective

/-- A source mass function, padded with zero mass at unused natural codes. -/
noncomputable def constructCmCodedMass (ν : E → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  by
    classical
    exact if hn : n ∈ Set.range (Encodable.encode : E → ℕ) then
      ν (constructCmCodeEquiv.symm ⟨n, hn⟩)
    else 0

theorem constructCmCodedMass_encode (ν : E → ℝ≥0∞) (x : E) :
    constructCmCodedMass ν (Encodable.encode x) = ν x := by
  classical
  simp [constructCmCodedMass, constructCmCodeEquiv,
    Equiv.ofInjective_symm_apply]

/-- Summing the padded mass over `ℕ` recovers exactly the source total mass. -/
theorem tsum_constructCmCodedMass (ν : E → ℝ≥0∞) :
    ∑' n, constructCmCodedMass ν n = ∑' x, ν x := by
  classical
  let c : ℕ → ℝ≥0∞ := constructCmCodedMass ν
  have hsupport : Function.support c ⊆ Set.range (Encodable.encode : E → ℕ) := by
    intro n hn
    by_contra hnot
    have hzero : c n = 0 := by simp [c, constructCmCodedMass, hnot]
    exact hn (by simpa [Function.mem_support] using hzero)
  calc
    ∑' n, c n = ∑' r : Set.range (Encodable.encode : E → ℕ), c r.1 :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' x : E, c (Encodable.encode x) := by
      symm
      exact Equiv.tsum_eq constructCmCodeEquiv (fun r : Set.range (Encodable.encode : E → ℕ) => c r.1)
    _ = ∑' x : E, ν x := by simp [c, constructCmCodedMass_encode]

/-- The transition matrix on `ℕ`: encoded states retain the source row and
unused states get a self-loop at 0, so every added row remains stochastic. -/
noncomputable def constructCmCodedTransition (P : E → E → ℝ≥0∞) (i j : ℕ) : ℝ≥0∞ :=
  by
    classical
    exact if hi : i ∈ Set.range (Encodable.encode : E → ℕ) then
      if hj : j ∈ Set.range (Encodable.encode : E → ℕ) then
        P (constructCmCodeEquiv.symm ⟨i, hi⟩) (constructCmCodeEquiv.symm ⟨j, hj⟩)
      else 0
    else if j = 0 then 1 else 0

theorem constructCmCodedTransition_encode_left
    (P : E → E → ℝ≥0∞) (x : E) (j : ℕ) :
    constructCmCodedTransition P (Encodable.encode x) j =
      constructCmCodedMass (P x) j := by
  classical
  have hi : Encodable.encode x ∈ Set.range (Encodable.encode : E → ℕ) :=
    Set.mem_range.mpr ⟨x, rfl⟩
  by_cases hj : j ∈ Set.range (Encodable.encode : E → ℕ)
  · simp [constructCmCodedTransition, constructCmCodedMass, hi, hj,
      constructCmCodeEquiv]
  · simp [constructCmCodedTransition, constructCmCodedMass, hi, hj]

theorem tsum_constructCmCodedTransition_row
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (x : E) :
    ∑' j, constructCmCodedTransition P (Encodable.encode x) j = 1 := by
  simp_rw [constructCmCodedTransition_encode_left]
  rw [tsum_constructCmCodedMass]
  exact hP x

theorem tsum_constructCmCodedMass_eq_one
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) :
    ∑' n, constructCmCodedMass ν n = 1 := by
  rw [tsum_constructCmCodedMass]
  exact hν

/-- Decode a valid natural code back to its source state, using `default` only
on the padded part of `ℕ`. -/
noncomputable def constructCmDecode (default : E) (n : ℕ) : E := by
  classical
  exact if hn : n ∈ Set.range (Encodable.encode : E → ℕ) then
    constructCmCodeEquiv.symm ⟨n, hn⟩
  else default

theorem constructCmDecode_encode (default x : E) :
    constructCmDecode default (Encodable.encode x) = x := by
  classical
  simp [constructCmDecode, constructCmCodeEquiv]

/-- The initial sampler on `E` obtained by decoding the sampler for the
zero-padded natural mass function. -/
noncomputable def constructCmInitialSamplerOnE
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) (default : E)
    (u : ↑unitInterval) : E :=
  constructCmDecode default
    (inverseCdfSamplerOnUnitInterval (constructCmCodedMass ν)
      (tsum_constructCmCodedMass_eq_one ν hν) u)

/-- The transition sampler on `E` obtained by encoding the current state,
sampling its padded natural row, and decoding the result. -/
noncomputable def constructCmTransitionSamplerOnE
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1) (default x : E)
    (u : ↑unitInterval) : E :=
  constructCmDecode default
    (inverseCdfSamplerOnUnitInterval
      (constructCmCodedMass (P x))
      (tsum_constructCmCodedMass_eq_one (P x) (hP x)) u)

/-- At every valid pair of natural codes, the padded transition matrix equals
the source transition mass. -/
theorem constructCmCodedTransition_encode_encode
    (P : E → E → ℝ≥0∞) (x y : E) :
    constructCmCodedTransition P (Encodable.encode x) (Encodable.encode y) = P x y := by
  rw [constructCmCodedTransition_encode_left]
  exact constructCmCodedMass_encode (P x) y

private theorem constructCmCodedMass_decode_fiber
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (ν : E → ℝ≥0∞) (default x : E) (n : ℕ) :
    constructCmCodedMass ν n *
        ((constructCmDecode default) ⁻¹' ({x} : Set E)).indicator 1 n =
      if n = Encodable.encode x then ν x else 0 := by
  classical
  by_cases hn : n ∈ Set.range (Encodable.encode : E → ℕ)
  · let y := constructCmCodeEquiv.symm ⟨n, hn⟩
    have hdecode : constructCmDecode default n = y := by
      simp [constructCmDecode, y, hn]
    by_cases hyx : y = x
    · have hcode : n = Encodable.encode x := by
        have he := congrArg constructCmCodeEquiv hyx
        have hv := congrArg Subtype.val he
        simpa [y, constructCmCodeEquiv] using hv
      subst n
      simp [constructCmCodedMass_encode, constructCmDecode_encode]
    · have hcode : n ≠ Encodable.encode x := by
        intro heq
        subst n
        apply hyx
        simpa [y, constructCmCodeEquiv] using
          (constructCmDecode_encode default x).symm
      simp [constructCmCodedMass, hn, hdecode, hyx, hcode]
  · have hcode : n ≠ Encodable.encode x := by
      intro heq
      subst n
      exact hn (Set.mem_range.mpr ⟨x, rfl⟩)
    simp [constructCmCodedMass, hn, hcode]

theorem constructCmDecode_codedMassLaw
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (ν : E → ℝ≥0∞) (default : E) :
    Measure.map (constructCmDecode default) (inverseCdfMassLaw (constructCmCodedMass ν)) =
      Measure.sum (fun x => ν x • Measure.dirac x) := by
  classical
  -- Every subset of the discrete natural-number domain is measurable.
  have hdecodeMeas : Measurable (constructCmDecode default) := by
    apply measurable_to_countable'
    intro x
    exact MeasurableSpace.measurableSet_top
  apply Measure.ext_of_singleton
  intro (x : E)
  rw [Measure.map_apply hdecodeMeas (measurableSet_singleton x)]
  change inverseCdfMassLaw (constructCmCodedMass ν)
      ((constructCmDecode default) ⁻¹' ({x} : Set E)) =
    (Measure.sum (fun y : E => ν y • Measure.dirac y)) {x}
  rw [inverseCdfMassLaw,
    Measure.sum_apply _ (MeasurableSet.preimage (measurableSet_singleton x) hdecodeMeas),
    Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  calc
    (∑' n, constructCmCodedMass ν n *
        ((constructCmDecode default) ⁻¹' ({x} : Set E)).indicator 1 n) = ν x := by
      simp_rw [constructCmCodedMass_decode_fiber]
      rw [tsum_eq_single (Encodable.encode x)]
      · simp
      · intro n hn
        simp [hn]
    _ = ∑' y : E, ν y * ({x} : Set E).indicator 1 y := by
      symm
      rw [tsum_eq_single x]
      · simp
      · intro y hy
        simp [hy]

/-- The decoded initial inverse-CDF sampler has the source initial law. -/
theorem constructCmInitialSamplerOnE_map_law
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1) (default : E) :
    Measure.map (constructCmInitialSamplerOnE ν hν default)
      (volume : Measure ↑unitInterval) = Measure.sum (fun x => ν x • Measure.dirac x) := by
  have hdecodeMeas : Measurable (constructCmDecode default) := by
    apply measurable_to_countable'
    intro x
    exact MeasurableSpace.measurableSet_top
  have hsampleMeas : Measurable
      (inverseCdfSamplerOnUnitInterval (constructCmCodedMass ν)
        (tsum_constructCmCodedMass_eq_one ν hν)) := by
    change Measurable (fun u : ↑unitInterval =>
      inverseCdfSamplerFromMass (constructCmCodedMass ν)
        (tsum_constructCmCodedMass_eq_one ν hν) u.val)
    exact (measurable_inverseCdfSamplerFromMass _ _).comp measurable_subtype_coe
  change Measure.map (constructCmDecode default ∘
      inverseCdfSamplerOnUnitInterval (constructCmCodedMass ν)
        (tsum_constructCmCodedMass_eq_one ν hν)) volume = _
  rw [← Measure.map_map hdecodeMeas hsampleMeas]
  rw [map_inverseCdfSamplerOnUnitInterval_eq_massLaw]
  exact constructCmDecode_codedMassLaw ν default

/-- Every decoded transition sampler has precisely its prescribed source
row law. -/
theorem constructCmTransitionSamplerOnE_map_law
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default x : E) :
    Measure.map (constructCmTransitionSamplerOnE P hP default x)
      (volume : Measure ↑unitInterval) = Measure.sum (fun y => P x y • Measure.dirac y) := by
  change Measure.map (constructCmInitialSamplerOnE (P x) (hP x) default)
    (volume : Measure ↑unitInterval) = _
  exact constructCmInitialSamplerOnE_map_law (P x) (hP x) default

end

end ProSto.Markov
