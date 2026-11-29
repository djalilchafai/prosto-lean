import ProSto.Brownian.BmpropUnboundedPaths

/-! Source `bmhit`/`bmreflec`: the explicitly printed convention that every
ambient null set belongs to F₀ turns the actual AE-continuous supremum into
an adapted measurable function. No everywhere path continuity is assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

/-- The exact null-set convention printed after `bmhit`. -/
def BrownianCompleteFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) : Prop :=
  ∀ N : Set Ω, P N = 0 → MeasurableSet[F 0] N

lemma brownian_completed_event_of_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F) (t : ℝ≥0)
    {A E : Set Ω} (hE : MeasurableSet[F t] E) (heq : A =ᵐ[P] E) :
    MeasurableSet[F t] A := by
  have hAE : P (A \ E) = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ A \ E := by
      filter_upwards [heq] with ω hω
      change (ω ∈ A) = (ω ∈ E) at hω
      simp only [mem_sdiff, hω, and_not_self, not_false_eq_true]
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
  have hEA : P (E \ A) = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ E \ A := by
      filter_upwards [heq] with ω hω
      change (ω ∈ A) = (ω ∈ E) at hω
      simp only [mem_sdiff, hω, and_not_self, not_false_eq_true]
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
  have h1 : MeasurableSet[F t] (A \ E) :=
    F.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ (hcomplete _ hAE)
  have h2 : MeasurableSet[F t] (E \ A) :=
    F.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ (hcomplete _ hEA)
  have hset : A = (E \ (E \ A)) ∪ (A \ E) := by ext ω; simp only [mem_union, mem_sdiff]; tauto
  rw [hset]
  exact (hE.diff h2).union h1

/-- Actual (unmodified) compact path supremum is adapted under precisely
that convention. -/
theorem brownian_pathSupremum_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Measurable[F t] (pathSupremum (B := B) t) := by
  classical
  by_cases ht : t = 0
  · subst t
    have he : pathSupremum (B := B) 0 = B 0 := by
      funext ω
      simp [pathSupremum, Set.Icc_self]
    rw [he]
    exact hm 0
  have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
  apply measurable_of_Ioi
  intro a
  apply brownian_completed_event_of_ae P F hcomplete t
    (E := bmpropRationalSupLevelEvent (B := B) t a)
  · let : MeasurableSpace Ω := F t
    unfold bmpropRationalSupLevelEvent
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : 0 ≤ q ∧ Real.toNNReal q ≤ t
    · rw [ite_eq_left hq]
      exact measurableSet_Ioi.preimage ((hm _).mono (F.mono hq.2) le_rfl)
    · rw [ite_eq_right hq]
      exact MeasurableSet.empty
  · filter_upwards [hc] with ω hω
    exact propext (pathSupremum_gt_iff_rational t htpos a ω hω)
end ProSto.Brownian
