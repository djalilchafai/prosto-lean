import ProSto.Brownian.ContinuousBoundedStoppingDyadic

/-! A past-measurable event can select between two capped stopping times
which agree before that past time. This permits conditional, rather than
only unconditional, bounded optional stopping. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def sourceItoStoppingEventMix {Ω : Type*} (τ : Ω → ℝ≥0∞) (A : Set Ω)
    (s t : ℝ≥0) [DecidablePred (· ∈ A)] (ω : Ω) : ℝ≥0∞ :=
  if ω ∈ A then min (τ ω) (t : ℝ≥0∞) else min (τ ω) (s : ℝ≥0∞)

lemma sourceItoStoppingEventMix_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ) (A : Set Ω)
    {s t : ℝ≥0} (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    [DecidablePred (· ∈ A)] : IsStoppingTime F (sourceItoStoppingEventMix τ A s t) := by
  intro u
  change MeasurableSet[F u] {ω | sourceItoStoppingEventMix τ A s t ω ≤ (u : ℝ≥0∞)}
  by_cases hus : u < s
  · have hsu : ¬ (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) := not_le.mpr (by exact_mod_cast hus)
    have htu : ¬ (t : ℝ≥0∞) ≤ (u : ℝ≥0∞) := not_le.mpr (by exact_mod_cast hus.trans_le hst)
    have he : {ω | sourceItoStoppingEventMix τ A s t ω ≤ (u : ℝ≥0∞)}={ω | τ ω ≤ (u : ℝ≥0∞)} := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [sourceItoStoppingEventMix,hω,min_le_iff,hsu,htu]
    rw [he]
    exact hτ u
  · have hsu : s ≤ u := le_of_not_gt hus
    have hAu : MeasurableSet[F u] A := F.mono hsu A hA
    have he : {ω | sourceItoStoppingEventMix τ A s t ω ≤ (u : ℝ≥0∞)}=
        (A ∩ {ω | min (τ ω) (t : ℝ≥0∞) ≤ (u : ℝ≥0∞)}) ∪
        (Aᶜ ∩ {ω | min (τ ω) (s : ℝ≥0∞) ≤ (u : ℝ≥0∞)}) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [sourceItoStoppingEventMix,hω]
    rw [he]
    exact (hAu.inter ((hτ.min_const t) u)).union (hAu.compl.inter ((hτ.min_const s) u))

lemma sourceItoStoppingEventMix_bound {Ω : Type*} (τ : Ω → ℝ≥0∞) (A : Set Ω)
    {s t : ℝ≥0} (hst : s ≤ t) [DecidablePred (· ∈ A)] (ω : Ω) :
    sourceItoStoppingEventMix τ A s t ω ≤ (t : ℝ≥0∞) := by
  unfold sourceItoStoppingEventMix
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_right _ _).trans (by exact_mod_cast hst)

lemma sourceIto_stoppedProcess_apply {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    MeasureTheory.stoppedProcess M τ t ω=M (min (τ ω) (t : ℝ≥0∞)).toNNReal ω := by
  have hn : min (τ ω) (t : ℝ≥0∞) ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  change M (min (t : ℝ≥0∞) (τ ω)).untopA ω=_
  rw [min_comm,← ENNReal.coe_toNNReal hn]
  rw [WithTop.untopA_eq_untop ENNReal.coe_ne_top]
  rfl

end
end ProSto.Brownian
