import ProSto.Markov.FiniteSourceInvariantProjection

/-! Source `rec-fini` invariant cone: the actual quotient recurrent classes,
with coefficients derived as their masses. Real coefficients are nonnegative
and finite, and the nonzero/probability conditions are explicit. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

instance sourceRecurrentClassIndex_finite [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) : Finite (sourceRecurrentClassIndex K hK) := by
  unfold sourceRecurrentClassIndex
  infer_instance

def sourceRecurrentClassMass (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (μ : E → ℝ≥0∞) (q : sourceRecurrentClassIndex K hK) : ℝ≥0∞ :=
  ∑' y,sourceInvariantClassProjection (sourceRecurrentClassSet K hK q) μ y

theorem sourceRecurrentClassMass_finite [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (μ : E → ℝ≥0∞) (hf : ∀ y,μ y≠⊤)
    (q : sourceRecurrentClassIndex K hK) : sourceRecurrentClassMass K hK μ q≠⊤ := by
  apply ne_of_lt
  apply finite_source_weight_total_lt_top
  intro y
  by_cases hy : y∈sourceRecurrentClassSet K hK q
  · simpa [sourceInvariantClassProjection,hy] using hf y
  · simp [sourceInvariantClassProjection,hy]

/-- Actual class projections reconstruct every finite invariant weight;
transient-state mass zero is derived from invariance. -/
theorem finite_source_invariant_projection_sum [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hf : ∀ y,μ y≠⊤) (y : E) :
    (∑' q : sourceRecurrentClassIndex K hK,
      sourceInvariantClassProjection (sourceRecurrentClassSet K hK q) μ y)=μ y := by
  by_cases hy : sourceStateRecurrent K hK y
  · let q := sourceRecurrentClassIndexOfState K hK y hy
    have hqy : y∈sourceRecurrentClassSet K hK q := rfl
    rw [tsum_eq_single q]
    · simp [sourceInvariantClassProjection,hqy]
    · intro r hr
      have hnot : y∉sourceRecurrentClassSet K hK r := fun h =>
        hr (sourceRecurrentClassIndex_unique K hK r q y h hqy)
      simp [sourceInvariantClassProjection,hnot]
  · have hz := finiteInvariantWeight_zero_at_transient K hK μ hμ
      (ne_of_lt (finite_source_weight_total_lt_top μ hf)) y
      ((sourceStateTransient_iff_not_recurrent K hK y).mpr hy)
    rw [hz]
    apply ENNReal.tsum_eq_zero.mpr
    intro q
    have hnot : y∉sourceRecurrentClassSet K hK q := fun h =>
      hy ((sourceRecurrent_iff_mem_indexClass K hK y).mpr ⟨q,h⟩)
    simp [sourceInvariantClassProjection,hnot]

theorem finite_source_invariant_class_decomposition [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hf : ∀ y,μ y≠⊤) (y : E) :
    μ y=∑' q : sourceRecurrentClassIndex K hK,
      sourceRecurrentClassMass K hK μ q*sourceRecurrentClassLaw K hK q y := by
  rw [← finite_source_invariant_projection_sum K hK μ hμ hf y]
  apply tsum_congr
  intro q
  exact finite_source_index_projection_proportional K hK q μ hμ hf y

def sourceRecurrentClassCombination [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (a : sourceRecurrentClassIndex K hK → ℝ) (y : E) : ℝ≥0∞ :=
  ∑' q,ENNReal.ofReal (a q)*sourceRecurrentClassLaw K hK q y

/-- Coefficients are the actual finite class masses converted to real values. -/
theorem finite_source_invariant_real_coefficients [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hf : ∀ y,μ y≠⊤) (hn : ∃ y,0<μ y) :
    ∃ a : sourceRecurrentClassIndex K hK → ℝ,
      (∀ q,0≤a q) ∧ (∃ q,0<a q) ∧ μ=sourceRecurrentClassCombination K hK a := by
  let a := fun q => (sourceRecurrentClassMass K hK μ q).toReal
  have ha (q) : ENNReal.ofReal (a q)=sourceRecurrentClassMass K hK μ q :=
    ENNReal.ofReal_toReal (sourceRecurrentClassMass_finite K hK μ hf q)
  have he : μ=sourceRecurrentClassCombination K hK a := by
    funext y
    change μ y=∑' q,ENNReal.ofReal (a q)*sourceRecurrentClassLaw K hK q y
    simp_rw [ha]
    exact finite_source_invariant_class_decomposition K hK μ hμ hf y
  refine ⟨a,fun q => ENNReal.toReal_nonneg,?_,he⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨y,hy⟩ := hn
  have hz : μ y=0 := by
    rw [he]
    apply ENNReal.tsum_eq_zero.mpr
    intro q
    rw [ENNReal.ofReal_eq_zero.mpr (hnone q),zero_mul]
  exact (ne_of_gt hy) hz

/-- Every combination is invariant; the coefficient conditions are imposed
separately to express exactly the source nonnegative nonzero measures. -/
theorem sourceRecurrentClassCombination_invariant [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (a : sourceRecurrentClassIndex K hK → ℝ) :
    InvariantENNWeight K (sourceRecurrentClassCombination K hK a) := by
  intro y
  unfold sourceRecurrentClassCombination
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro q
  calc
    (∑' z,K z y*(ENNReal.ofReal (a q)*sourceRecurrentClassLaw K hK q z)) =
        ENNReal.ofReal (a q)*(∑' z,K z y*sourceRecurrentClassLaw K hK q z) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      ac_rfl
    _ = ENNReal.ofReal (a q)*sourceRecurrentClassLaw K hK q y := by
      rw [(sourceRecurrentClassLaw_properties K hK q).1 y]

theorem sourceRecurrentClassCombination_total [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (a : sourceRecurrentClassIndex K hK → ℝ) :
    (∑' y,sourceRecurrentClassCombination K hK a y)=∑' q,ENNReal.ofReal (a q) := by
  unfold sourceRecurrentClassCombination
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro q
  rw [ENNReal.tsum_mul_left,(sourceRecurrentClassLaw_properties K hK q).2.1,mul_one]

/-- The actual source probability criterion is the real coefficient sum one. -/
theorem sourceRecurrentClassCombination_probability_iff [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (a : sourceRecurrentClassIndex K hK → ℝ)
    (ha : ∀ q,0≤a q) :
    (∑' y,sourceRecurrentClassCombination K hK a y)=1 ↔ (∑' q,a q)=1 := by
  let := Fintype.ofFinite (sourceRecurrentClassIndex K hK)
  rw [sourceRecurrentClassCombination_total,tsum_fintype,tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg (fun q _ => ha q)]
  constructor
  · intro he
    have h := congrArg ENNReal.toReal he
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun q _ => ha q))] using h
  · intro he
    rw [he]
    simp

/-- Nonnegative coefficients not all zero give exactly a nonzero source
invariant measure with finite singleton masses. -/
theorem sourceRecurrentClassCombination_source_measure [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (a : sourceRecurrentClassIndex K hK → ℝ)
    (_ha : ∀ q,0≤a q) (hn : ∃ q,0<a q) :
    InvariantENNWeight K (sourceRecurrentClassCombination K hK a) ∧
      (∀ y,sourceRecurrentClassCombination K hK a y≠⊤) ∧
      ∃ y,0<sourceRecurrentClassCombination K hK a y := by
  refine ⟨sourceRecurrentClassCombination_invariant K hK a,?_,?_⟩
  · have htotal : (∑' y,sourceRecurrentClassCombination K hK a y)≠⊤ := by
      rw [sourceRecurrentClassCombination_total]
      exact ne_of_lt (finite_source_weight_total_lt_top (fun q => ENNReal.ofReal (a q)) (by simp))
    exact ENNReal.ne_top_of_tsum_ne_top htotal
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨y,hy⟩ := (probabilityENNWeight_finite_nonzero (sourceRecurrentClassLaw K hK q)
      (sourceRecurrentClassLaw_properties K hK q).2.1).2
    refine ⟨y,?_⟩
    have hp : 0<ENNReal.ofReal (a q)*sourceRecurrentClassLaw K hK q y :=
      ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) (ne_of_gt hy)
    change 0<∑' r,ENNReal.ofReal (a r)*sourceRecurrentClassLaw K hK r y
    exact hp.trans_le (ENNReal.le_tsum (f:=fun r => ENNReal.ofReal (a r)*sourceRecurrentClassLaw K hK r y) q)

end ProSto.Markov
