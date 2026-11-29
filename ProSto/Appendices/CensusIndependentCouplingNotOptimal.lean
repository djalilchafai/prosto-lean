import ProSto.Appendices.TotalVariationFullSourceTheorem

/-!
# The independent coupling is not always optimal

Source: `ch-appendices.tex` (v2), proof of Lemma `vt` (v), lines 86–87:
"Le cas indépendant de loi μ⊗ν ne convient pas forcément."

The proof of (v) must construct a pair `(X,Y)` with marginals `μ`, `ν` and
`P(X = Y) = 1 - d_VT(μ,ν)`, i.e. `P(X ≠ Y) = d_VT(μ,ν)`. The sentence says that
the independent pair (joint law `μ ⊗ ν`) need not achieve this. We give an
explicit counterexample on the project's own objects (`sourceTotalVariation`,
the measure `Measure.prod`, and the optimal-coupling clause of
`vt_full_source_theorem`): on `E = Bool` with `μ = ν` uniform, `d_VT(μ,ν) = 0`
but the independent law gives `P(X ≠ Y) = 1/2` (so `P(X = Y) = 1/2 < 1`).
We state it both for the joint law `μ.prod ν` and for arbitrary independent
random variables `X`, `Y` on any probability space with laws `μ`, `ν`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Appendices

/-- The uniform law on the two-point space `Bool`. -/
def censusUniformBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

theorem censusUniformBool_singleton (b : Bool) : censusUniformBool {b} = 2⁻¹ := by
  simp [censusUniformBool]

instance censusUniformBool_isProbability : IsProbabilityMeasure censusUniformBool := by
  constructor
  have : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _),
    censusUniformBool_singleton, censusUniformBool_singleton, ENNReal.inv_two_add_inv_two]

/-- The total variation distance of a law to itself is zero. -/
theorem census_sourceTotalVariation_self {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : Measure E) : sourceTotalVariation μ μ = 0 := by
  unfold sourceTotalVariation
  simp

/-- Under the independent law `μ ⊗ μ` with `μ` uniform on `Bool`, the two
coordinates differ with probability `1/2`. -/
theorem census_uniformBool_prod_disagreement :
    (censusUniformBool.prod censusUniformBool) {z : Bool × Bool | z.1 ≠ z.2} = 2⁻¹ := by
  have hset : {z : Bool × Bool | z.1 ≠ z.2} =
      ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true}) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [hset, measure_union, Measure.prod_prod, Measure.prod_prod,
    censusUniformBool_singleton, censusUniformBool_singleton]
  · rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · rw [Set.disjoint_left]; rintro ⟨a, b⟩ h1 h2; simp_all
  · exact (measurableSet_singleton _).prod (measurableSet_singleton _)

/-- Lines 86–87 of `ch-appendices.tex` (v2), joint-law form: there exist
probability laws `μ`, `ν` on a countable `E` for which the independent coupling
`μ ⊗ ν` (which has marginals `μ`, `ν`) does not realize
`P(X ≠ Y) = d_VT(μ,ν)`: here `d_VT(μ,ν) = 0 < 1/2 = (μ⊗ν){x ≠ y}`, i.e.
`(μ⊗ν){x = y} = 1/2 < 1 = 1 - d_VT(μ,ν)`, while an optimal coupling
(`vt_full_source_theorem`, clause (v)) does exist. -/
theorem census_independent_coupling_not_optimal :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (μ.prod ν).map Prod.fst = μ ∧ (μ.prod ν).map Prod.snd = ν ∧
      sourceTotalVariation μ ν = 0 ∧
      ((μ.prod ν) {z | z.1 ≠ z.2}).toReal = 1 / 2 ∧
      ((μ.prod ν) {z | z.1 = z.2}).toReal = 1 / 2 ∧
      sourceTotalVariation μ ν < ((μ.prod ν) {z | z.1 ≠ z.2}).toReal ∧
      ((μ.prod ν) {z | z.1 = z.2}).toReal < 1 - sourceTotalVariation μ ν := by
  refine ⟨censusUniformBool, censusUniformBool, inferInstance, inferInstance,
    by rw [Measure.map_fst_prod, measure_univ, one_smul],
    by rw [Measure.map_snd_prod, measure_univ, one_smul], census_sourceTotalVariation_self _, ?_, ?_, ?_, ?_⟩
  · rw [census_uniformBool_prod_disagreement]; norm_num
  · have hc : {z : Bool × Bool | z.1 = z.2} = {z | z.1 ≠ z.2}ᶜ := by ext; simp
    rw [hc, prob_compl_eq_one_sub (by measurability), census_uniformBool_prod_disagreement,
      ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
    norm_num
  · rw [census_sourceTotalVariation_self, census_uniformBool_prod_disagreement]; norm_num
  · have hc : {z : Bool × Bool | z.1 = z.2} = {z | z.1 ≠ z.2}ᶜ := by ext; simp
    rw [census_sourceTotalVariation_self, hc, prob_compl_eq_one_sub (by measurability),
      census_uniformBool_prod_disagreement,
      ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
    norm_num

/-- Lines 86–87, random-variable form: for `μ = ν` uniform on `Bool`, ANY
independent pair `(X, Y)` with these laws, on any probability space, has
`P(X ≠ Y) = 1/2 > 0 = d_VT(μ,ν)`, so it is not an optimal coupling. -/
theorem census_independent_pair_not_optimal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → Bool)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hXlaw : P.map X = censusUniformBool) (hYlaw : P.map Y = censusUniformBool) :
    (P {ω | X ω ≠ Y ω}).toReal = 1 / 2 ∧
      sourceTotalVariation censusUniformBool censusUniformBool = 0 ∧
      sourceTotalVariation censusUniformBool censusUniformBool <
        (P {ω | X ω ≠ Y ω}).toReal := by
  have hjoint : P.map (fun ω => (X ω, Y ω)) = censusUniformBool.prod censusUniformBool := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind,
      hXlaw, hYlaw]
  have he : P {ω | X ω ≠ Y ω} = 2⁻¹ := by
    have := census_uniformBool_prod_disagreement
    rw [← hjoint, Measure.map_apply (hX.prodMk hY) (by measurability)] at this
    exact this
  refine ⟨?_, census_sourceTotalVariation_self _, ?_⟩
  · rw [he]; norm_num
  · rw [he, census_sourceTotalVariation_self]; norm_num

end ProSto.Appendices
