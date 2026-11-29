import ProSto.Conditioning.DiscreteObservationConditionalExpectationBridge
import ProSto.Conditioning.SourceDiscreteConditionalLawRatio

/-! Census exhaustiveness item `cx-conditionnement:L0742-L0748`,
ch-conditionnement.tex (v2) lines 742–748.

The course recalls, as the discrete analogue of the density formula, that
(via `P(Y = y) = ∑_x P(X = x, Y = y)`)
`E(X | Y = y) = ∑_x x P(X = x | Y = y) = ∑_x x P(X = x, Y = y) / ∑_x P(X = x, Y = y)`.
Here `E(X | Y = y)` is the course's notation `h(y)` where `E(X | Y) = h(Y)`
(v2 lines 705–711 and 73–96): `h(Y)` is `σ(Y)`-measurable and
`E(X 1_B) = E(h(Y) 1_B)` for every `B ∈ σ(Y)`. The discrete conditional
probability is `P(X = x | Y = y) = P(X = x, Y = y) / P(Y = y)` (v2 line 67).

We work with real `X, Y` on the original probability space, `X` integrable
with countable range (sums run over the actual values of `X`), and `y` with
`P(Y = y) > 0`. The middle expression commented out on line 747 is not
formalized. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace ProSto.Conditioning

/-- Marginal identity `P(Y = y) = ∑_x P(X = x, Y = y)`, the sum running over
the (countable) range of `X`, in `[0, ∞]`. -/
theorem census_discrete_marginal_eq_tsum_joint
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXCount : (Set.range X).Countable) (y : ℝ) :
    P {ω | Y ω = y} = ∑' x : Set.range X, P {ω | X ω = (x : ℝ) ∧ Y ω = y} := by
  have : Countable (Set.range X) := hXCount.to_subtype
  have hU : {ω | Y ω = y} = ⋃ x : Set.range X, {ω | X ω = (x : ℝ) ∧ Y ω = y} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_range]
    constructor
    · intro h
      exact ⟨X ω, ⟨ω, rfl⟩, rfl, h⟩
    · rintro ⟨_, _, _, h⟩
      exact h
  rw [hU]
  refine measure_iUnion ?_ ?_
  · intro a b hab
    refine Set.disjoint_left.2 ?_
    intro ω ha hb
    exact hab (Subtype.ext (ha.1.symm.trans hb.1))
  · intro x
    exact (measurableSet_eq_fun hX measurable_const).inter
      (measurableSet_eq_fun hY measurable_const)

/-- Real-valued marginal identity `P(Y = y) = ∑_x P(X = x, Y = y)`. -/
theorem census_discrete_marginal_real_eq_tsum_joint
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXCount : (Set.range X).Countable) (y : ℝ) :
    P.real {ω | Y ω = y} =
      ∑' x : Set.range X, P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} := by
  rw [measureReal_def, census_discrete_marginal_eq_tsum_joint P X Y hX hY hXCount y,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  rfl

/-- Any version `h` of `E(X | Y = y)`, i.e. any `h` with
`E(X 1_B) = E(h(Y) 1_B)` for all `B ∈ σ(Y)`, equals at a positive-mass value
`y` the normalized integral over `{Y = y}`, i.e. the mean of the
conditional law of `X` given `{Y = y}`. -/
theorem census_discrete_version_eq_conditional_law_mean
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXInt : Integrable X P) (h : ℝ → ℝ)
    (hTest : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
      ∫ ω in B, h (Y ω) ∂P = ∫ ω in B, X ω ∂P)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    h y = ∫ x, x ∂((P[| {ω | Y ω = y}]).map X) := by
  set B : Set Ω := {ω | Y ω = y} with hBdef
  have hBmeas : MeasurableSet B := measurableSet_eq_fun hY measurable_const
  have hBsig : MeasurableSet[MeasurableSpace.comap Y inferInstance] B :=
    ⟨{y}, measurableSet_singleton y, by ext ω; simp [B]⟩
  have hconst : ∫ ω in B, h (Y ω) ∂P = P.real B * h y := by
    rw [setIntegral_congr_fun hBmeas (g := fun _ => h y) (fun ω hω => by
      simp only [B, mem_ofPred_eq] at hω; simp [hω]), setIntegral_const, smul_eq_mul]
  have hpos : 0 < P.real B := ENNReal.toReal_pos (ne_of_gt hy) (measure_ne_top P B)
  have hmean := (sourceDiscreteObservation_conditional_law_mean_integrable
    P Y X hY hX y hy hXInt).2
  rw [hmean, ← hTest B hBsig, hconst, ENNReal.toReal_inv, ← measureReal_def]
  change h y = (P.real B)⁻¹ * (P.real B * h y)
  field_simp

/-- Main statement, v2 lines 742–748. For a discrete pair (`X` with countable
range, integrable), every version `h` of `E(X | Y = ·)` (the weak
`σ(Y)`-identity of the course) satisfies, at each `y` with `P(Y = y) > 0`,
* `P(Y = y) = ∑_x P(X = x, Y = y)`;
* `h(y) = ∑_x x P(X = x | Y = y)` with `P(X = x | Y = y) = P(X = x, Y = y) / P(Y = y)`;
* `h(y) = (∑_x x P(X = x, Y = y)) / (∑_x P(X = x, Y = y))`.
Sums run over the actual values of `X`. Such a version `h` exists
(`sourceDiscreteObservation_integrable_conditional_expectation`, when `Y`
also has countable range). -/
theorem census_discrete_conditional_expectation_joint_ratio
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXCount : (Set.range X).Countable) (hXInt : Integrable X P) (h : ℝ → ℝ)
    (hTest : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
      ∫ ω in B, h (Y ω) ∂P = ∫ ω in B, X ω ∂P)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    P.real {ω | Y ω = y} =
        ∑' x : Set.range X, P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} ∧
      h y = ∑' x : Set.range X,
        (x : ℝ) * (P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} / P.real {ω | Y ω = y}) ∧
      h y = (∑' x : Set.range X, (x : ℝ) * P.real {ω | X ω = (x : ℝ) ∧ Y ω = y}) /
        (∑' x : Set.range X, P.real {ω | X ω = (x : ℝ) ∧ Y ω = y}) := by
  have hMarg := census_discrete_marginal_real_eq_tsum_joint P X Y hX hY hXCount y
  have hMid : h y = ∑' x : Set.range X,
      (x : ℝ) * (P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} / P.real {ω | Y ω = y}) := by
    rw [census_discrete_version_eq_conditional_law_mean P X Y hX hY hXInt h hTest y hy,
      sourceDiscreteObservation_conditional_law_mean_countable_sum P Y X hY hX hXCount y hy hXInt]
    refine tsum_congr (fun x => ?_)
    have hr : (P[| {ω | Y ω = y}]).map X {(x : ℝ)} =
        P {ω | X ω = (x : ℝ) ∧ Y ω = y} / P {ω | Y ω = y} :=
      source_discrete_conditionalLaw_atom_ratio P X Y hX hY (x : ℝ) y hy
    rw [mul_comm, measureReal_def, hr, ENNReal.toReal_div, ← measureReal_def,
      ← measureReal_def]
  refine ⟨hMarg, hMid, ?_⟩
  rw [hMid, ← hMarg, ← tsum_div_const]
  refine tsum_congr (fun x => ?_)
  ring

/-- Existence form for a discrete pair (both `X` and `Y` with countable
range, `X` integrable): the course's conditional expectation `E(X | Y) = h(Y)`
exists (σ(Y)-measurable, integrable, weak identity on `σ(Y)`), and at every
`y` with `P(Y = y) > 0` the factor `h(y) = E(X | Y = y)` is given by the
discrete formulas of v2 lines 742–748. -/
theorem census_discrete_pair_conditional_expectation_joint_ratio
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXCount : (Set.range X).Countable) (hYCount : (Set.range Y).Countable)
    (hXInt : Integrable X P) :
    ∃ h : ℝ → ℝ,
      Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) ∧
      Integrable (fun ω => h (Y ω)) P ∧
      (∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
        ∫ ω in B, h (Y ω) ∂P = ∫ ω in B, X ω ∂P) ∧
      ∀ y, 0 < P {ω | Y ω = y} →
        P.real {ω | Y ω = y} =
            ∑' x : Set.range X, P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} ∧
          h y = ∑' x : Set.range X,
            (x : ℝ) * (P.real {ω | X ω = (x : ℝ) ∧ Y ω = y} / P.real {ω | Y ω = y}) ∧
          h y = (∑' x : Set.range X, (x : ℝ) * P.real {ω | X ω = (x : ℝ) ∧ Y ω = y}) /
            (∑' x : Set.range X, P.real {ω | X ω = (x : ℝ) ∧ Y ω = y}) := by
  obtain ⟨h, hMeas, hInt, _, hTest⟩ :=
    sourceDiscreteObservation_integrable_conditional_expectation P Y hY hYCount X hXInt
  exact ⟨h, hMeas, hInt, hTest, fun y hy =>
    census_discrete_conditional_expectation_joint_ratio P X Y hX hY hXCount hXInt h hTest y hy⟩

end ProSto.Conditioning
