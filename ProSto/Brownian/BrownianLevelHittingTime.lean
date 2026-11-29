import ProSto.Brownian.BmpropFullSourceTheorem

/-! Literal first level hit, with infinity on paths never reaching the level.
Only path continuity is needed for the deterministic first-hit assertions. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
namespace ProSto.Brownian

def brownianLevelHittingTime {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  if ({t : ℝ≥0 | B t ω = a}).Nonempty then
    ((sInf {t : ℝ≥0 | B t ω = a} : ℝ≥0) : ℝ≥0∞) else ∞

/-- Equality with the literal extended infimum, including the empty hit set. -/
lemma brownianLevelHittingTime_eq_iInf {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    brownianLevelHittingTime B a ω = ⨅ t : ℝ≥0, ⨅ (_ : B t ω = a), (t : ℝ≥0∞) := by
  classical
  unfold brownianLevelHittingTime
  split_ifs with h
  · rw [ENNReal.coe_sInf h]
    rfl
  · symm
    apply iInf_eq_top.mpr
    intro t
    apply iInf_eq_top.mpr
    intro ht
    exact (h ⟨t, ht⟩).elim

lemma brownianLevelHittingTime_ne_top_iff {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    brownianLevelHittingTime B a ω ≠ ∞ ↔ ∃ t, B t ω = a := by
  classical
  simp only [brownianLevelHittingTime]
  split_ifs with h
  · simp only [ENNReal.coe_ne_top, ne_eq, not_false_eq_true, true_iff]
    exact h
  · simp only [ne_eq, not_true_eq_false, false_iff]
    exact h

lemma brownianLevelHittingTime_hit {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hc : Continuous (fun t => B t ω))
    (h : brownianLevelHittingTime B a ω ≠ ∞) :
    B (brownianLevelHittingTime B a ω).toNNReal ω = a := by
  classical
  have hn : ({t : ℝ≥0 | B t ω = a}).Nonempty :=
    (brownianLevelHittingTime_ne_top_iff B a ω).mp h
  have hclosed : IsClosed {t : ℝ≥0 | B t ω = a} :=
    isClosed_eq hc continuous_const
  have hi := hclosed.csInf_mem hn (OrderBot.bddBelow _)
  simpa [brownianLevelHittingTime, hn] using hi

lemma brownianLevelHittingTime_le_of_hit {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : B t ω = a) : brownianLevelHittingTime B a ω ≤ t := by
  classical
  have hn : ({s : ℝ≥0 | B s ω = a}).Nonempty := ⟨t, ht⟩
  simp only [brownianLevelHittingTime, ite_eq_left hn, ENNReal.coe_le_coe]
  exact csInf_le (OrderBot.bddBelow _) ht

lemma brownianLevelHittingTime_le_iff {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (t : ℝ≥0)
    (hc : Continuous (fun s => B s ω)) :
    brownianLevelHittingTime B a ω ≤ t ↔ ∃ s ≤ t, B s ω = a := by
  constructor
  · intro h
    have hn : brownianLevelHittingTime B a ω ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top h
    refine ⟨(brownianLevelHittingTime B a ω).toNNReal, ?_,
      brownianLevelHittingTime_hit B a ω hc hn⟩
    exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn).trans_le h)
  · rintro ⟨s, hs, hh⟩
    exact (brownianLevelHittingTime_le_of_hit B a ω s hh).trans
      (ENNReal.coe_le_coe.mpr hs)

/-- The actual first hit is finite simultaneously for every real level. -/
theorem brownianLevelHittingTime_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, brownianLevelHittingTime B a ω < ∞ ∧
      B (brownianLevelHittingTime B a ω).toNNReal ω = a := by
  filter_upwards [bmprop_full_source_paths hB hm, hB.cont] with ω hω hc
  intro a
  have hn : brownianLevelHittingTime B a ω ≠ ∞ := by
    apply (brownianLevelHittingTime_ne_top_iff B a ω).mpr
    by_contra hh
    have hempty : levelHitTimes (fun t => B t ω) a = ∅ := by
      ext t
      simp only [levelHitTimes, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ht => hh ⟨t, ht⟩
    exact hω.2.2.1 a (hempty ▸ bddAbove_empty)
  exact ⟨lt_top_iff_ne_top.mpr hn, brownianLevelHittingTime_hit B a ω hc hn⟩
end ProSto.Brownian
