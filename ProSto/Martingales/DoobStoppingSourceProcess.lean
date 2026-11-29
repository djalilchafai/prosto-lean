import ProSto.Martingales.DoobStoppedProcess
import ProSto.Martingales.PredictableTransformSourceLemma
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Source stopped-process theorem allowing infinite stopping times

Source: `ch-martingales.tex:doobstopping`, clause(i) and its predictable
transform proof. The actual Mathlib stopped process is identified with the
source transform for T : Ω → ℕ ∪ {∞}; T is never replaced by a totalized
finite-valued map. The submartingale and supermartingale clauses share H.
-/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales

def sourceStoppingIntegrand {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  if (n : WithTop ℕ) ≤ T ω then 1 else 0

/-- The exact source telescoping identity, including paths with T=∞. -/
theorem source_stoppedProcess_eq_initial_transform
    {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess X T n ω = X 0 ω + discreteTransform (sourceStoppingIntegrand T) X n ω := by
  classical
  cases hT : T ω with
  | top =>
    have h := stoppedAt_eq_initial_add_transform X (fun _ => n) n ω
    have hleft : stoppedProcess X T n ω = X n ω :=
      stoppedProcess_eq_of_le (by simp [hT])
    rw [hleft]
    change X n ω = _
    calc
      X n ω = X 0 ω + discreteTransform (doobStoppingIntegrand (fun _ => n)) X n ω := by
        simpa only [stoppedAt, min_self] using h
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hn : k ≤ n := (Finset.mem_Icc.mp hk).2
        simp [sourceStoppingIntegrand, doobStoppingIntegrand, hT, hn]
  | coe t =>
    have h := stoppedAt_eq_initial_add_transform X (fun _ => t) n ω
    have he : stoppedProcess X T n ω = stoppedAt X (fun _ => t) n ω := by
      simp only [stoppedProcess, stoppedAt, hT]
      have hc : min (n : WithTop ℕ) (t : WithTop ℕ) = ((min n t : ℕ) : WithTop ℕ) := by
        norm_cast
      simp only [Nat.cast_withTop] at hc
      rw [hc]
      exact congrArg (fun k : ℕ => X k ω)
        (WithTop.untopD_coe (Classical.arbitrary ℕ) (min n t))
    rw [he, h]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [sourceStoppingIntegrand, doobStoppingIntegrand, hT]

/-- The actual stopping indicator is bounded, nonnegative and predictable. -/
theorem sourceStoppingIntegrand_properties
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    IsStronglyPredictable ℱ (sourceStoppingIntegrand T) ∧
    (∀ n ω, ‖sourceStoppingIntegrand T n ω‖ ≤ 1) ∧
    (∀ n ω, 0 ≤ sourceStoppingIntegrand T n ω) := by
  have hz : StronglyMeasurable[ℱ 0] (sourceStoppingIntegrand T 0) := by
    have he : sourceStoppingIntegrand T 0 = (fun _ => (1 : ℝ)) := by
      funext ω
      simp [sourceStoppingIntegrand]
    rw [he]
    exact stronglyMeasurable_const
  have hs (n : ℕ) : StronglyMeasurable[ℱ n] (sourceStoppingIntegrand T (n + 1)) := by
    have he : sourceStoppingIntegrand T (n + 1) =
        fun ω => if T ω ≤ n then 0 else 1 := by
      funext ω
      cases ht : T ω with
      | top => simp [sourceStoppingIntegrand, ht]
      | coe t =>
        simp only [sourceStoppingIntegrand, ht, Nat.cast_withTop]
        change (if ((n + 1 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ) then (1 : ℝ) else 0) =
          if (t : WithTop ℕ) ≤ (n : WithTop ℕ) then 0 else 1
        simp only [Nat.cast_withTop, WithTop.coe_le_coe]
        by_cases h : t ≤ n
        · simp [h, show ¬ n + 1 ≤ t by omega]
        · simp [h, show n + 1 ≤ t by omega]
    rw [he]
    exact (Measurable.ite (hT n) measurable_const measurable_const).stronglyMeasurable
  refine ⟨IsStronglyPredictable.of_measurable_add_one hz hs, ?_, ?_⟩
  · intro n ω
    simp only [sourceStoppingIntegrand]
    split_ifs <;> norm_num
  · intro n ω
    simp only [sourceStoppingIntegrand]
    split_ifs <;> norm_num

/-- Clause(i), with each of the three original process assumptions independent. -/
theorem doobStopping_source_stopped_process
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    (Martingale X ℱ μ → Martingale (stoppedProcess X T) ℱ μ) ∧
    (Submartingale X ℱ μ → Submartingale (stoppedProcess X T) ℱ μ) ∧
    (Supermartingale X ℱ μ → Supermartingale (stoppedProcess X T) ℱ μ) := by
  obtain ⟨hp, hb, hn⟩ := sourceStoppingIntegrand_properties ℱ T hT
  have he : stoppedProcess X T = fun n ω => X 0 ω +
      discreteTransform (sourceStoppingIntegrand T) X n ω := by
    funext n ω
    exact source_stoppedProcess_eq_initial_transform X T n ω
  have ht := predictableTransform_source_lemma μ ℱ (sourceStoppingIntegrand T) X
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖sourceStoppingIntegrand T n ω‖ ≤ C :=
    ⟨1, by norm_num, hb⟩
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    exact (martingale_const_fun ℱ μ (hm.stronglyMeasurable 0) (hm.integrable 0)).add
      (ht.2.1 hp hbound hm)
  · intro hs
    exact (martingale_const_fun ℱ μ (hs.stronglyMeasurable 0) (hs.integrable 0)).submartingale.add
      (ht.2.2.2 hp hbound hn hs)
  · intro hs
    exact (martingale_const_fun ℱ μ (hs.stronglyMeasurable 0) (hs.integrable 0)).supermartingale.add
      (ht.2.2.1 hp hbound hn hs)

end ProSto.Martingales
