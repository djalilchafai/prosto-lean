import ProSto.Conditioning.DiscreteConditionalProbabilityRatioSource

/-! Source occurrence `ch-conditionnement.tex:claim-950-155`, lines 950–953.
On a positive-mass observation fiber, the conditional law of `X` is the
pushforward of the restricted-and-renormalized probability measure. Its mass
at `x` is the joint atom divided by the observation-atom mass. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- In arbitrary discrete measurable state spaces, the conditional law at a
positive-mass observation atom assigns to each state atom the joint atom
probability divided by the observation-atom probability. -/
theorem source_discrete_conditionalLaw_atom_ratio_general
    {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableEq E]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableEq F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (x : E) (y : F) (_hy : 0 < P {ω | Y ω = y}) :
    (P[| {ω | Y ω = y}]).map X {z | z = x} =
      P {ω | X ω = x ∧ Y ω = y} / P {ω | Y ω = y} := by
  have hB : MeasurableSet {ω | Y ω = y} :=
    measurableSet_eq_fun hY measurable_const
  have hA : MeasurableSet {ω | X ω = x} :=
    measurableSet_eq_fun hX measurable_const
  have hAtom : MeasurableSet {z : E | z = x} := measurableSet_singleton x
  rw [Measure.map_apply hX hAtom]
  change P[{ω | X ω = x} | {ω | Y ω = y}] = _
  rw [cond_apply hB P {ω | X ω = x}, ENNReal.div_eq_inv_mul]
  apply congrArg (fun t : ℝ≥0∞ => (P {ω | Y ω = y})⁻¹ * t)
  congr 1
  ext ω
  simp [and_comm]

/-- Any conditional-law kernel which disintegrates the actual joint law has
the same atom ratio at every positive-mass observation atom. -/
theorem source_conditionalKernel_atom_ratio_of_disintegration
    {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableEq E]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableEq F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : ProbabilityTheory.Kernel F E) [ProbabilityTheory.IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K)
    (x : E) (y : F) (hy : 0 < P {ω | Y ω = y}) :
    K y {z | z = x} =
      P {ω | X ω = x ∧ Y ω = y} / P {ω | Y ω = y} := by
  have hA : MeasurableSet {z : E | z = x} := measurableSet_singleton x
  have hB : MeasurableSet {z : F | z = y} := measurableSet_singleton y
  have hPair : Measurable (fun ω => (Y ω, X ω)) := hY.prodMk hX
  have hPre : (fun ω => (Y ω, X ω)) ⁻¹' ({y} ×ˢ {x}) =
      {ω | Y ω = y ∧ X ω = x} := by
    ext ω
    simp
  have hmap : P.map (fun ω => (Y ω, X ω)) ({y} ×ˢ {x}) =
      P {ω | Y ω = y ∧ X ω = x} := by
    have h : P.map (fun ω => (Y ω, X ω)) ({y} ×ˢ {x}) =
        P ((fun ω => (Y ω, X ω)) ⁻¹' ({y} ×ˢ {x})) :=
      Measure.map_apply (μ := P) hPair (hB.prod hA)
    rw [hPre] at h
    exact h
  have hYmap : (P.map Y) {y} = P {ω | Y ω = y} := by
    calc
      (P.map Y) {y} = P (Y ⁻¹' {y}) := Measure.map_apply hY hB
      _ = P {ω | Y ω = y} := rfl
  have hJointAtom : P {ω | X ω = x ∧ Y ω = y} =
      K y {z | z = x} * P {ω | Y ω = y} := by
    calc
      P {ω | X ω = x ∧ Y ω = y} =
          P {ω | Y ω = y ∧ X ω = x} := by congr 1; ext ω; simp [and_comm]
      _ = (P.map (fun ω => (Y ω, X ω))) ({y} ×ˢ {x}) := hmap.symm
      _ = ((P.map Y) ⊗ₘ K) ({y} ×ˢ {x}) := by rw [hJoint]
      _ = ∫⁻ y' in {y}, K y' {z | z = x} ∂P.map Y :=
        Measure.compProd_apply_prod hB hA
      _ = K y {z | z = x} * (P.map Y) {y} := by rw [lintegral_singleton]
      _ = K y {z | z = x} * P {ω | Y ω = y} := by rw [hYmap]
  have hden : P {ω | Y ω = y} ≠ 0 := ne_of_gt hy
  have hdenTop : P {ω | Y ω = y} ≠ ∞ := (measure_lt_top P _).ne
  rw [ENNReal.div_eq_inv_mul]
  have hcancelled : P {ω | Y ω = y} * K y {z | z = x} =
      P {ω | X ω = x ∧ Y ω = y} := by
    rw [mul_comm]
    exact hJointAtom.symm
  calc
    K y {z | z = x} =
        (P {ω | Y ω = y})⁻¹ *
          (P {ω | Y ω = y} * K y {z | z = x}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hden hdenTop, one_mul]
    _ = (P {ω | Y ω = y})⁻¹ * P {ω | X ω = x ∧ Y ω = y} := by
          rw [hcancelled]

/-- The atom of the conditional law of `X` given a positive-mass event
`{Y = y}` is the joint atom probability divided by `P(Y = y)`. This is the
measure-valued version of the discrete conditional-probability ratio. -/
theorem source_discrete_conditionalLaw_atom_ratio
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (x y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    (P[| {ω | Y ω = y}]).map X {z | z = x} =
      P {ω | X ω = x ∧ Y ω = y} / P {ω | Y ω = y} := by
  have hXatom : MeasurableSet {ω | X ω = x} :=
    measurableSet_eq_fun hX measurable_const
  have hAtom : MeasurableSet {z : ℝ | z = x} := measurableSet_singleton x
  rw [Measure.map_apply hX hAtom]
  have hratio := discrete_conditional_probability_ratio_source
    P X Y hX hY x y hy
  rcases hratio with ⟨_, _, hratio⟩
  simpa only [Set.preimage, Set.mem_ofPred_eq] using hratio

end ProSto.Conditioning
