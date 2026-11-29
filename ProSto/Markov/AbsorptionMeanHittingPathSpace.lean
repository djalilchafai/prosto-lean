import ProSto.Markov.AbsorptionMeanHittingLimit
import ProSto.Markov.AbsorptionFiniteHittingRecurrencePath
import ProSto.Markov.AbsorptionPathProbabilityResidual

/-!
# Path-space truncations for the mean hitting time

Source: `ch-markov.tex:1238–1280`, item (ii). The finite truncation of the
hitting time is represented by its discrete layer-cake formula: it counts the
integers `k < n` for which the trajectory has avoided `F` through time `k`.
This is `min(T_F,n)` including the convention `T_F = ∞` if there is no hit.

This module proves the finite layer-cake expectation identity under the
Ionescu–Tulcea path law. The remaining step recurrence and the increasing-limit
identification are recorded below as explicit unfinished bridges, not assumed.
-/

open MeasureTheory ProbabilityTheory
open Filter Topology
open Classical
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The event that the path has avoided `F` through time `n`. -/
def pathAvoidSet (n : ℕ) (F : Set E) : Set (ℕ → E) :=
  (pathHitSet n F)ᶜ

/-- Measurability of the finite-horizon avoidance event. -/
theorem measurableSet_pathHitSet (n : ℕ) {F : Set E} (hF : MeasurableSet F) :
    MeasurableSet (pathHitSet n F) := by
  rw [show pathHitSet n F = ⋃ k : Finset.Iic n, {ω | ω k.1 ∈ F} by
    ext ω
    simp [pathHitSet]]
  exact MeasurableSet.iUnion fun k => hF.preimage (measurable_pi_apply k.1)

theorem measurableSet_pathAvoidSet (n : ℕ) {F : Set E} (hF : MeasurableSet F) :
    MeasurableSet (pathAvoidSet n F) :=
  (measurableSet_pathHitSet n hF).compl

/-- The pathwise truncated hitting time, in tail-sum form. Each summand is one
exactly when no hit has occurred by that time. -/
noncomputable def pathHittingTimeTruncated (n : ℕ) (F : Set E) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, if ω ∈ pathAvoidSet k F then 1 else 0

theorem pathHittingTimeTruncated_zero (F : Set E) (ω : ℕ → E) :
    pathHittingTimeTruncated 0 F ω = 0 := by
  simp [pathHittingTimeTruncated]

theorem pathHittingTimeTruncated_succ (n : ℕ) (F : Set E) (ω : ℕ → E) :
    pathHittingTimeTruncated (n + 1) F ω =
      pathHittingTimeTruncated n F ω +
        (if ω ∈ pathAvoidSet n F then 1 else 0) := by
  rw [pathHittingTimeTruncated, Finset.sum_range_succ, pathHittingTimeTruncated]

/-- The finite truncation is measurable as a finite sum of measurable
avoidance indicators. -/
theorem measurable_pathHittingTimeTruncated (n : ℕ) {F : Set E}
    (hF : MeasurableSet F) : Measurable (pathHittingTimeTruncated n F) := by
  induction n with
  | zero =>
      change Measurable (fun _ : ℕ → E => (0 : ℝ≥0∞))
      exact measurable_const
  | succ n ih =>
      rw [show pathHittingTimeTruncated (n + 1) F = fun ω =>
        pathHittingTimeTruncated n F ω +
          (if ω ∈ pathAvoidSet n F then 1 else 0) by
            funext ω
            exact pathHittingTimeTruncated_succ n F ω]
      exact ih.add (Measurable.ite (measurableSet_pathAvoidSet n hF)
        measurable_const measurable_const)

/-- The path-space hitting time, represented as the increasing supremum of
its finite truncations. This is the standard extended-valued encoding that
assigns `∞` to trajectories that never hit `F`. -/
noncomputable def pathHittingTime (F : Set E) (ω : ℕ → E) : ℝ≥0∞ :=
  ⨆ n, pathHittingTimeTruncated n F ω

theorem pathHittingTimeTruncated_le_succ (F : Set E) (n : ℕ) (ω : ℕ → E) :
    pathHittingTimeTruncated n F ω ≤ pathHittingTimeTruncated (n + 1) F ω := by
  rw [pathHittingTimeTruncated_succ]
  exact le_add_right le_rfl

theorem pathHittingTimeTruncated_monotone (F : Set E) (ω : ℕ → E) :
    Monotone (fun n => pathHittingTimeTruncated n F ω) :=
  monotone_nat_of_le_succ (pathHittingTimeTruncated_le_succ F · ω)

theorem pathHitSet_mono_for_pathSpace (F : Set E) {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → E)
    (hHit : ω ∈ pathHitSet m F) : ω ∈ pathHitSet n F := by
  rcases hHit with ⟨k, hkm, hkF⟩
  exact ⟨k, le_trans hkm hmn, hkF⟩

/-- If no hit has occurred by `n`, the layer-cake truncation is exactly `n`. -/
theorem pathHittingTimeTruncated_eq_horizon_of_noHit
    (F : Set E) (n : ℕ) (ω : ℕ → E) (hno : ω ∉ pathHitSet n F) :
    pathHittingTimeTruncated n F ω = n := by
  classical
  unfold pathHittingTimeTruncated
  have hterms : ∀ k ∈ Finset.range n, (if ω ∈ pathAvoidSet k F then (1 : ℝ≥0∞) else 0) = 1 := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have havoid : ω ∉ pathHitSet k F := by
      intro hhit
      rcases hhit with ⟨j, hjk, hjF⟩
      exact hno ⟨j, le_trans hjk (Nat.le_of_lt hkn), hjF⟩
    simp [pathAvoidSet, havoid]
  rw [Finset.sum_congr rfl hterms]
  simp

/-- A hit already seen by time `m` makes every later truncation constant. -/
theorem pathHittingTimeTruncated_eq_after_hit
    (F : Set E) (m : ℕ) (ω : ℕ → E) (hHit : ω ∈ pathHitSet m F) :
    ∀ n, m ≤ n → pathHittingTimeTruncated n F ω =
      pathHittingTimeTruncated m F ω := by
  intro n hmn
  have haux : ∀ d, pathHittingTimeTruncated (m + d) F ω =
      pathHittingTimeTruncated m F ω := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        have hHitN : ω ∈ pathHitSet (m + d) F :=
          pathHitSet_mono_for_pathSpace F (by omega) ω hHit
        have hAvoidN : ω ∉ pathAvoidSet (m + d) F := by
          simpa [pathAvoidSet] using hHitN
        rw [show m + (d + 1) = (m + d) + 1 by omega,
          pathHittingTimeTruncated_succ]
        simp [hAvoidN, ih]
  have hdecomp : n = m + (n - m) := by omega
  rw [hdecomp]
  exact haux (n - m)

/-- Each finite truncation is bounded by its horizon. -/
theorem pathHittingTimeTruncated_le_horizon (F : Set E) (n : ℕ) (ω : ℕ → E) :
    pathHittingTimeTruncated n F ω ≤ n := by
  classical
  unfold pathHittingTimeTruncated
  calc
    (∑ k ∈ Finset.range n, if ω ∈ pathAvoidSet k F then (1 : ℝ≥0∞) else 0) ≤
        ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by
          apply Finset.sum_le_sum
          intro k hk
          split_ifs <;> simp
    _ = n := by simp

/-- The tail-sum variable is genuinely `min(T_F,n)` at each finite horizon.
The proof splits according to whether a hit has occurred by time `n`. -/
theorem pathHittingTimeTruncated_eq_min_hittingTime
    (F : Set E) (n : ℕ) (ω : ℕ → E) :
    pathHittingTimeTruncated n F ω = min (pathHittingTime F ω) n := by
  by_cases hHit : ω ∈ pathHitSet n F
  · have hlim : pathHittingTime F ω = pathHittingTimeTruncated n F ω := by
      unfold pathHittingTime
      apply le_antisymm
      · apply iSup_le
        intro j
        by_cases hj : j ≤ n
        · exact pathHittingTimeTruncated_monotone F ω hj
        · have hEq := pathHittingTimeTruncated_eq_after_hit F n ω hHit j (by omega)
          rw [hEq]
      · exact le_iSup (fun j : ℕ => pathHittingTimeTruncated j F ω) n
    rw [hlim]
    exact (min_eq_left (pathHittingTimeTruncated_le_horizon F n ω)).symm
  · have hvalue := pathHittingTimeTruncated_eq_horizon_of_noHit F n ω hHit
    have hnle : (n : ℝ≥0∞) ≤ pathHittingTime F ω := by
      rw [pathHittingTime]
      calc
        (n : ℝ≥0∞) = pathHittingTimeTruncated n F ω := hvalue.symm
        _ ≤ ⨆ j, pathHittingTimeTruncated j F ω :=
          le_iSup (fun j : ℕ => pathHittingTimeTruncated j F ω) n
    rw [hvalue, min_eq_right hnle]

theorem measurable_pathHittingTime (F : Set E) (hF : MeasurableSet F) :
    Measurable (pathHittingTime F) := by
  apply Measurable.iSup
  intro n
  exact measurable_pathHittingTimeTruncated n hF

/-- Monotone convergence identifies the path-space mean hitting time with
the increasing limit of the finite-truncation expectations. -/
theorem lintegral_pathHittingTime_tendsto_truncations
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    Tendsto
      (fun n => ∫⁻ ω, pathHittingTimeTruncated n F ω
        ∂homogeneousMarkovPathMeasure K hrow x) atTop
      (𝓝 (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x)) := by
  have hmono (ω : ℕ → E) : Monotone (fun n => pathHittingTimeTruncated n F ω) :=
    pathHittingTimeTruncated_monotone F ω
  have hpoint (ω : ℕ → E) : Tendsto (fun n => pathHittingTimeTruncated n F ω)
      atTop (𝓝 (pathHittingTime F ω)) := by
    rw [pathHittingTime]
    exact tendsto_atTop_iSup (hmono ω)
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    exact (measurable_pathHittingTimeTruncated n hF).aemeasurable
  · exact Filter.Eventually.of_forall fun ω => hmono ω
  · exact Filter.Eventually.of_forall fun ω => hpoint ω

/-- Integrating the finite layer-cake sum gives the sum of the finite-horizon
avoidance probabilities under the actual path law. -/
theorem lintegral_pathHittingTimeTruncated
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (n : ℕ) :
    ∫⁻ ω, pathHittingTimeTruncated n F ω ∂homogeneousMarkovPathMeasure K hrow x =
      ∑ k ∈ Finset.range n,
        homogeneousMarkovPathMeasure K hrow x (pathAvoidSet k F) := by
  induction n with
  | zero => simp [pathHittingTimeTruncated]
  | succ n ih =>
      rw [show (fun ω : ℕ → E => pathHittingTimeTruncated (n + 1) F ω) =
        fun ω => pathHittingTimeTruncated n F ω +
          (if ω ∈ pathAvoidSet n F then 1 else 0) by
            funext ω
            exact pathHittingTimeTruncated_succ n F ω]
      rw [lintegral_add_left (measurable_pathHittingTimeTruncated n hF), ih]
      rw [show (fun ω : ℕ → E => if ω ∈ pathAvoidSet n F then 1 else 0) =
        (pathAvoidSet n F).indicator (fun _ => (1 : ℝ≥0∞)) by
          funext ω
          by_cases hω : ω ∈ pathAvoidSet n F <;> simp [hω]]
      rw [lintegral_indicator (measurableSet_pathAvoidSet n hF)]
      simp [Finset.sum_range_succ]

/-- Avoidance has the complementary probability to the source's finite hit
recurrence, since the path law is a probability measure. -/
theorem homogeneousMarkovPathMeasure_avoid_eq_one_sub_hittingRecurrence
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (n : ℕ) :
    homogeneousMarkovPathMeasure K hrow x (pathAvoidSet n F) =
      1 - finiteHittingRecurrence K F n x := by
  rw [pathAvoidSet, measure_compl
    (measurableSet_pathHitSet n hF) (measure_ne_top _ _)]
  rw [homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
    K hrow F hF x n]
  simp

/-- Consequently the expectation of the finite truncation is the finite sum
of the complementary finite-hit probabilities. This is the tail-sum form of
`Eˣ[min(T_F,n)]`; the separate mean recurrence is not conflated with the hit
recurrence. -/
theorem lintegral_pathHittingTimeTruncated_eq_survivalSum
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (n : ℕ) :
    ∫⁻ ω, pathHittingTimeTruncated n F ω ∂homogeneousMarkovPathMeasure K hrow x =
      ∑ k ∈ Finset.range n, (1 - finiteHittingRecurrence K F k x) := by
  rw [lintegral_pathHittingTimeTruncated K hrow F hF x n]
  apply Finset.sum_congr rfl
  intro k hk
  exact homogeneousMarkovPathMeasure_avoid_eq_one_sub_hittingRecurrence
    K hrow F hF x k

end ProSto.Markov
