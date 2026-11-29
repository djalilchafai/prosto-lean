import ProSto.Martingales.ContinuousLocalGlobalDyadicLeftProcess
import ProSto.Martingales.ContinuousLocalRawStoppingMartingale

/-! Actual stopped finite-left-sum adaptation from actual stopped input
adaptation. No raw path continuity or complete filtration is needed: finite
algebra and past coefficient measurability establish the result directly. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

private lemma continuousLocal_stopped_grid_min {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (a t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun s ω => M (min s a) ω) τ t ω=
      stoppedProcess M τ (min t a) ω := by
  have hu (x : ℝ≥0) : (x : WithTop ℝ≥0).untopA=x := by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
    rfl
  cases hτω : τ ω with
  | top =>
    simp only [stoppedProcess,hτω,
      min_eq_left (show (t : WithTop ℝ≥0) ≤ ⊤ from le_top),
      min_eq_left (show ((min t a : ℝ≥0) : WithTop ℝ≥0) ≤ ⊤ from le_top),hu]
  | coe r =>
    simp only [stoppedProcess,hτω,← WithTop.coe_min,hu]
    congr 1
    exact min_right_comm t r a

 theorem continuousLocal_stopped_simpleLeftSum_identity {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (a : ℕ → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (continuousLocal_simpleLeftSum M a N) τ t ω=
      ∑ i ∈ Finset.range N, M (a i) ω*
        (stoppedProcess M τ (min t (a (i+1))) ω-stoppedProcess M τ (min t (a i)) ω) := by
  change (∑ i ∈ Finset.range N, M (a i) ω*
    (stoppedProcess (fun s ω => M (min s (a (i+1))) ω) τ t ω-
      stoppedProcess (fun s ω => M (min s (a i)) ω) τ t ω))=_
  apply Finset.sum_congr rfl
  intro i hi
  rw [continuousLocal_stopped_grid_min,continuousLocal_stopped_grid_min]

 theorem continuousLocal_stopped_simpleLeftSum_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (hm : StronglyAdapted F M) (hs : StronglyAdapted F (stoppedProcess M τ))
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    StronglyAdapted F (stoppedProcess (continuousLocal_simpleLeftSum M a N) τ) := by
  intro t
  have hterm (i : ℕ) : StronglyMeasurable[F t] (fun ω => M (a i) ω*
      (stoppedProcess M τ (min t (a (i+1))) ω-stoppedProcess M τ (min t (a i)) ω)) := by
    by_cases hti : t ≤ a i
    · have he : (fun ω => M (a i) ω*
          (stoppedProcess M τ (min t (a (i+1))) ω-stoppedProcess M τ (min t (a i)) ω))=
          (fun _ => (0 : ℝ)) := by
        funext ω
        simp [min_eq_left hti,min_eq_left (hti.trans (ha (Nat.le_succ i)))]
      rw [he]
      exact stronglyMeasurable_const
    · exact ((hm (a i)).mono (F.mono (le_of_not_ge hti))).mul
        (((hs _).mono (F.mono (min_le_left _ _))).sub ((hs _).mono (F.mono (min_le_left _ _))))
  have hsum : StronglyMeasurable[F t] (fun ω => ∑ i ∈ Finset.range N, M (a i) ω*
      (stoppedProcess M τ (min t (a (i+1))) ω-stoppedProcess M τ (min t (a i)) ω)) :=
    by
      induction N with
      | zero => simpa using (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => (0 : ℝ)))
      | succ N ih =>
        convert ih.add (hterm N) using 1
        funext ω
        simp only [Finset.sum_range_succ,Pi.add_apply]
  convert hsum using 1
  funext ω
  exact continuousLocal_stopped_simpleLeftSum_identity M τ a N t ω

end
end ProSto.Martingales
