import ProSto.Brownian.BmreflecSupremumReflection

/-! Source bmreflec(iii): split according to the endpoint, use (ii), the
Gaussian symmetry and absence of atoms, then identify the actual supremum law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma brownian_pathSupremum_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (fun r => B r ω))
    (t : ℝ≥0) : Measurable (pathSupremum (B := B) t) := by
  let F : Filtration ℝ≥0 mΩ := ⟨fun _ => mΩ, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hF : BrownianCompleteFiltration P F := by
    intro N hN
    exact @measurableSet_of_null Ω mΩ P N inferInstance hN
  exact brownian_pathSupremum_adapted P F hF B hm hc t

lemma brownian_positive_time_no_atom {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) : P {ω | B t ω = a} = 0 := by
  let : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht.ne'
  have hh := (hB.toIsPreBrownianReal.hasLaw_eval t).measure_eq (measurableSet_singleton a)
  have hset : {ω | B t ω = a} = {ω | ({a} : Set ℝ) (B t ω)} := by ext ω; rfl
  rw [hset]
  exact hh.trans (measure_singleton a)

lemma brownian_eval_symmetric_tails {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) (a : ℝ) :
    P {ω | B t ω ≤ -a} = P {ω | a ≤ B t ω} := by
  have hh : P.map (B t) = P.map (fun ω => -B t ω) :=
    (hB.toIsPreBrownianReal.hasLaw_eval t).map_eq.trans
      (hB.neg.toIsPreBrownianReal.hasLaw_eval t).map_eq.symm
  have he := congrArg (fun μ => μ (Iic (-a))) hh
  rw [Measure.map_apply (hm t) measurableSet_Iic,
    ] at he
  have hn : Measurable (fun ω => -B t ω) := (hm t).neg
  rw [Measure.map_apply hn measurableSet_Iic] at he
  have hright : (fun ω => -B t ω) ⁻¹' Iic (-a) = {ω | a ≤ B t ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hright] at he
  exact he

/-- The actual compact supremum and absolute endpoint have equal upper tails. -/
theorem bmreflec_supremum_abs_tails {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    P {ω | a ≤ pathSupremum (B := B) t ω} = P {ω | a ≤ |B t ω|} := by
  let L : Set Ω := {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ a}
  let R : Set Ω := {ω | a < B t ω}
  have hR : MeasurableSet R := measurableSet_lt measurable_const (hm t)
  have hsplit : {ω | a ≤ pathSupremum (B := B) t ω} =ᵐ[P] L ∪ R := by
    filter_upwards [hB.cont] with ω hc
    have hv := brownian_eval_le_pathSupremum B ω t hc
    change (a ≤ pathSupremum (B := B) t ω) =
      ((a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ a) ∨ a < B t ω)
    apply propext
    constructor
    · intro h
      by_cases hh : B t ω ≤ a
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr (lt_of_not_ge hh)
    · rintro (h | h)
      · exact h.1
      · exact h.le.trans hv
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro ω hL hR
    exact (not_lt_of_ge hL.2) hR
  have hsup : P {ω | a ≤ pathSupremum (B := B) t ω} =
      P {ω | a ≤ B t ω} + P R := by
    rw [measure_congr hsplit, measure_union hd hR]
    have hh := bmreflec_supremum_reflection P B hB hm a ha a le_rfl t
    have hlevel : 2*a-a = a := by ring
    simpa only [hlevel] using congrArg (fun z => z + P R) hh
  let N : Set Ω := {ω | B t ω ≤ -a}
  have hd' : Disjoint N R := by
    apply disjoint_left.mpr
    intro ω hN hR
    have hh : B t ω ≤ -a := hN
    have hh' : a < B t ω := hR
    linarith
  have hne : ∀ᵐ ω ∂P, B t ω ≠ a := by
    apply ae_iff.mpr
    simpa only [not_not] using brownian_positive_time_no_atom hB t ht a
  have habs : {ω | a ≤ |B t ω|} =ᵐ[P] N ∪ R := by
    filter_upwards [hne] with ω hω
    change (a ≤ |B t ω|) = (B t ω ≤ -a ∨ a < B t ω)
    apply propext
    rw [le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (lt_of_le_of_ne h (Ne.symm hω))
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h.le
  rw [hsup, measure_congr habs, measure_union hd' hR]
  exact congrArg (fun z => z + P R) (brownian_eval_symmetric_tails hB hm t a).symm

/-- Literal item (iii), with the genuine raw compact supremum and t=0 retained. -/
theorem bmreflec_supremum_abs_law {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) : P.map (pathSupremum (B := B) t) = P.map (fun ω => |B t ω|) := by
  by_cases ht : t = 0
  · subst t
    apply Measure.map_congr
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [pathSupremum, Icc_self, hω]
  have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
  have hS := brownian_pathSupremum_measurable P B hm hB.cont t
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply hS measurableSet_Ici,
    Measure.map_apply (hm t).abs measurableSet_Ici]
  by_cases ha : 0 ≤ a
  · exact bmreflec_supremum_abs_tails P B hB hm t htpos a ha
  · have hsup : ∀ᵐ ω ∂P, a ≤ pathSupremum (B := B) t ω := by
      filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
      have hcompact : IsCompact ((fun r => B r ω) '' Icc (0 : ℝ≥0) t) := isCompact_Icc.image hc
      have hh : B 0 ω ≤ pathSupremum (B := B) t ω :=
        le_csSup hcompact.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
      rw [hz] at hh
      exact (le_of_not_ge ha).trans hh
    have habs : ∀ ω, a ≤ |B t ω| := fun ω => (le_of_not_ge ha).trans (abs_nonneg _)
    apply measure_congr
    filter_upwards [hsup] with ω hω
    exact propext (iff_of_true hω (habs ω))
end ProSto.Brownian
