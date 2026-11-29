import ProSto.Brownian.BmreflecSupremumReflection
import Mathlib.Data.EReal.Operations

/-! Reflection-proof containment, French1140–1151. The raw extended-real
supremum gives an unconditional pointwise containment, even on exceptional
unbounded paths. It equals the existing real compact supremum for every
bounded path, hence on one measurable full event simultaneously for all
horizons of the source Brownian process. No counterexample is fabricated
from a totalized real supremum on an unbounded set. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def pathSupremumExtended {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EReal :=
  ⨆ s : Icc (0 : ℝ≥0) t, (B s ω : EReal)

lemma eval_le_pathSupremumExtended {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : (B t ω : EReal) ≤ pathSupremumExtended B t ω :=
  le_iSup_of_le ⟨t,⟨bot_le,le_rfl⟩⟩ le_rfl

/-- The displayed algebraic chain, with the raw supremum in its complete
ordered codomain. No continuity, path boundedness or probability premise. -/
theorem reflection_endpoint_chain_extended {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (a b : ℝ) (hb : b ≤ a) :
    {ω | 2*a-b ≤ B t ω} = {ω | a-b ≤ B t ω-a} ∧
    {ω | a-b ≤ B t ω-a} ⊆ {ω | 0 ≤ B t ω-a} ∧
    {ω | 0 ≤ B t ω-a} ⊆ {ω | (a : EReal) ≤ pathSupremumExtended B t ω} := by
  refine ⟨?_,?_,?_⟩
  · ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · intro ω hω
    change a-b ≤ B t ω-a at hω
    change 0 ≤ B t ω-a
    linarith
  · intro ω hω
    change 0 ≤ B t ω-a at hω
    exact (EReal.coe_le_coe (show a ≤ B t ω by linarith)).trans
      (eval_le_pathSupremumExtended B t ω)

/-- On every raw bounded compact-time path, the real and extended-real
suprema agree. Boundedness is not inferred for exceptional unbounded paths. -/
theorem pathSupremumExtended_eq_real_of_bddAbove {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hb : BddAbove ((fun s => B s ω) '' Icc (0 : ℝ≥0) t)) :
    pathSupremumExtended B t ω=(pathSupremum (B := B) t ω : EReal) := by
  have hn : ((fun s => B s ω) '' Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨B 0 ω,0,⟨bot_le,bot_le⟩,rfl⟩
  have hu : pathSupremumExtended B t ω ≤ (pathSupremum (B := B) t ω : EReal) := by
    apply iSup_le
    intro s
    exact EReal.coe_le_coe (le_csSup hb ⟨s,s.property,rfl⟩)
  have htop : pathSupremumExtended B t ω ≠ ⊤ :=
    (hu.trans_lt (EReal.coe_lt_top _)).ne
  have hbot : pathSupremumExtended B t ω ≠ ⊥ := by
    have hl : (B 0 ω : EReal) ≤ pathSupremumExtended B t ω :=
      le_iSup_of_le ⟨0,⟨bot_le,bot_le⟩⟩ le_rfl
    exact ((EReal.bot_lt_coe _).trans_le hl).ne'
  apply le_antisymm hu
  rw [← EReal.coe_toReal htop hbot]
  apply EReal.coe_le_coe
  apply csSup_le hn
  rintro y ⟨s,hs,rfl⟩
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal htop hbot]
  exact le_iSup_of_le ⟨s,hs⟩ le_rfl

/-- The actual source interpretation: one measurable full event carries
both codomain agreement and the real-supremum containment for ALL horizons
and thresholds simultaneously. No completion of the probability space. -/
theorem reflection_endpoint_chain_common_good_event {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∃ C : Set Ω, MeasurableSet C ∧ P C=1 ∧ ∀ ω ∈ C, ∀ t : ℝ≥0,
      pathSupremumExtended B t ω=(pathSupremum (B := B) t ω : EReal) ∧
      ∀ a b : ℝ, b ≤ a → (2*a-b ≤ B t ω → a ≤ pathSupremum (B := B) t ω) := by
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  refine ⟨Nᶜ,hN.compl,?_,?_⟩
  · rw [measure_compl hN (measure_ne_top P N),hnull]
    simp
  · intro ω hω t
    have hcont : Continuous (fun s => B s ω) := by
      by_contra hbad
      exact hω (hsub hbad)
    have hb : BddAbove ((fun s : ℝ≥0 => B s ω) '' Icc (0 : ℝ≥0) t) :=
      (isCompact_Icc.image hcont).bddAbove
    refine ⟨pathSupremumExtended_eq_real_of_bddAbove B t ω hb,?_⟩
    intro a b hba hbt
    have heval := le_csSup hb (show B t ω ∈ (fun s => B s ω) '' Icc (0 : ℝ≥0) t from
      ⟨t,⟨bot_le,le_rfl⟩,rfl⟩)
    change B t ω ≤ pathSupremum (B := B) t ω at heval
    linarith

theorem brownian_reflection_endpoint_common_good_event {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ C : Set Ω, MeasurableSet C ∧ P C=1 ∧ ∀ ω ∈ C, ∀ t : ℝ≥0,
      pathSupremumExtended B t ω=(pathSupremum (B := B) t ω : EReal) ∧
      ∀ a b : ℝ, b ≤ a → (2*a-b ≤ B t ω → a ≤ pathSupremum (B := B) t ω) :=
  reflection_endpoint_chain_common_good_event P B hB.cont

end ProSto.Brownian
