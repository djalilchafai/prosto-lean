import ProSto.Brownian.BmreflecHittingReflection

/-! Source bmreflec(i)--(ii): identify the actual first-hit event with the
actual compact supremum event, and remove the redundant hit condition from
the reflected upper endpoint event. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma brownian_hit_le_iff_sup_of_zero {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a) (ω : Ω) (t : ℝ≥0)
    (hc : Continuous (fun r => B r ω)) (hz : B 0 ω = 0) :
    brownianLevelHittingTime B a ω ≤ t ↔ a ≤ pathSupremum (B := B) t ω := by
  rw [brownianLevelHittingTime_le_iff_inf_sup B a ω t hc]
  have hcompact : IsCompact ((fun r => B r ω) '' Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.image hc
  have hi : pathInfimum (B := B) t ω ≤ a := by
    have hh : B 0 ω ∈ (fun r => B r ω) '' Icc (0 : ℝ≥0) t :=
      ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    exact (csInf_le hcompact.bddBelow hh).trans (hz ▸ ha)
  exact and_iff_right hi

lemma brownian_eval_le_pathSupremum {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (hc : Continuous (fun r => B r ω)) : B t ω ≤ pathSupremum (B := B) t ω := by
  have hcompact : IsCompact ((fun r => B r ω) '' Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.image hc
  exact le_csSup hcompact.bddAbove ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩

/-- Literal item (ii), including t=0 and a=0. -/
theorem bmreflec_supremum_reflection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : b ≤ a) (t : ℝ≥0) :
    P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} =
      P {ω | 2*a-b ≤ B t ω} := by
  have hL : {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} =ᵐ[P]
      {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω ≤ b} := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
    exact propext (and_congr_left fun _ => (brownian_hit_le_iff_sup_of_zero B a ha ω t hc hz).symm)
  have hR : {ω | brownianLevelHittingTime B a ω ≤ t ∧ 2*a-b ≤ B t ω} =ᵐ[P]
      {ω | 2*a-b ≤ B t ω} := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
    apply propext
    constructor
    · exact And.right
    · intro hω
      refine ⟨(brownian_hit_le_iff_sup_of_zero B a ha ω t hc hz).mpr ?_, hω⟩
      exact (show a ≤ B t ω by linarith).trans (brownian_eval_le_pathSupremum B ω t hc)
  exact (measure_congr hL).trans
    ((bmreflec_hitting_reflection P B hB hm a b t).trans (measure_congr hR))

/-- Literal item (i), with exactly the displayed reflected displacements. -/
theorem bmreflec_source_hitting_symmetry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a b : ℝ) (t : ℝ≥0) :
    P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
      P {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a} := by
  have hL : {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
      {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω ≤ b} := by
    ext ω
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1, by linarith⟩
  have hR : {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a} =
      {ω | brownianLevelHittingTime B a ω ≤ t ∧ 2*a-b ≤ B t ω} := by
    ext ω
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hL, hR]
  exact bmreflec_hitting_reflection P B hB hm a b t
end ProSto.Brownian
