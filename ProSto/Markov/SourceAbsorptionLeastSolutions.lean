import ProSto.Markov.AbsorptionFullSourceTheorem
import ProSto.Markov.SourceClosedSetAbsorbingState

/-! The two least nonnegative solutions in the absorption theorem and the
signed generator row sums for a closed target, chapter lines 1224–1256. -/

open MeasureTheory Set
open scoped ENNReal
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E] (S : SourceMarkovProcess Ω E) (F : Set E)

/-- The hitting probability is the least nonnegative vector satisfying the
literal two-branch boundary and harmonic equation. -/
theorem hitting_probability_least_solution [DecidablePred (· ∈ F)] :
    let K := S.transition
    let a := sourceFirstHitProbability K S.transition_row_sum F
    IsLeast {v : E → ℝ≥0∞ | ∀ x, v x = if x ∈ F then 1 else ∑' y, K x y * v y} a := by
  have h := absorption_full_source_theorem _ S.transition_row_sum F
  constructor
  · intro x
    by_cases hx : x ∈ F <;> simp [hx, h.probability_boundary, h.probability_step]
  · intro v hv
    exact h.probability_minimal v (fun x hx => by simpa [hx] using hv x)
      (fun x hx => by simpa [hx] using hv x)

/-- The mean entrance time is the least extended nonnegative solution,
with a zero boundary and a unit time increment off the target. -/
theorem hitting_mean_least_solution [DecidablePred (· ∈ F)] :
    let K := S.transition
    let m := sourceFirstHitMean K S.transition_row_sum F
    IsLeast {v : E → ℝ≥0∞ | ∀ x, v x = if x ∈ F then 0 else 1 + ∑' y, K x y * v y} m := by
  have h := absorption_full_source_theorem _ S.transition_row_sum F
  constructor
  · intro x
    by_cases hx : x ∈ F <;> simp [hx, h.mean_boundary, h.mean_step]
  · intro v hv
    exact h.mean_minimal v (fun x hx => by simpa [hx] using hv x)
      (fun x hx => by simpa [hx] using hv x)

private theorem generator_hasSum {E : Type*} [DecidableEq E] (K : E → E → ℝ≥0∞)
    (v : E → ℝ≥0∞) (x : E) (hf : (∑' y, K x y * v y) ≠ ⊤) :
    HasSum (fun y => ((K x y).toReal - (if x = y then 1 else 0)) * (v y).toReal)
      ((∑' y, (K x y).toReal * (v y).toReal) - (v x).toReal) := by
  have hs := (ENNReal.summable_toReal hf).hasSum
  simp only [ENNReal.toReal_mul] at hs
  have hid : HasSum (fun y => (if x = y then (1 : ℝ) else 0) * (v y).toReal) (v x).toReal := by
    have he (y : E) : (if x = y then (1 : ℝ) else 0) * (v y).toReal =
        if x = y then (v x).toReal else 0 := by
      by_cases hx : x = y <;> simp [hx]
    simpa only [he] using (hasSum_ite_eq' x (v x).toReal : HasSum _ _)
  simpa only [sub_mul] using hs.sub hid

/-- For closed F both extended column-vector equations hold on every row.
The signed generator series is summable with value zero for the probability,
and with value minus the complement indicator on every finite-mean row. -/
theorem closed_target_generator_series [DecidableEq E] [DecidablePred (· ∈ F)]
    (hc : sourceKernelClassClosed S.transition S.transition_row_sum F) :
    let K := S.transition
    let a := sourceFirstHitProbability K S.transition_row_sum F
    let m := sourceFirstHitMean K S.transition_row_sum F
    let L := fun x y => (K x y).toReal - (if x = y then 1 else 0 : ℝ)
    ∀ x, (∑' y, K x y * a y) = a x ∧
      HasSum (fun y => L x y * (a y).toReal) 0 ∧
      (if x ∈ F then 0 else 1) + (∑' y, K x y * m y) = m x ∧
      (m x ≠ ⊤ → HasSum (fun y => L x y * (m y).toReal) (-(if x ∈ F then 0 else 1 : ℝ))) := by
  dsimp only
  let K := S.transition
  let a := sourceFirstHitProbability K S.transition_row_sum F
  let m := sourceFirstHitMean K S.transition_row_sum F
  have h := absorption_full_source_theorem K S.transition_row_sum F
  have he := (closedSet_iff_no_exit_edge K S.transition_row_sum F).1 hc
  intro x
  have hf : (∑' y, K x y * a y) ≠ ⊤ := by
    rw [h.closed_probability he x]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (h.probability_le_one x)
  refine ⟨h.closed_probability he x,?_,?_,?_⟩
  · have hz : (∑' y, (K x y).toReal * (a y).toReal) - (a x).toReal = 0 :=
      h.closed_probability_generator he x
    exact hz ▸ generator_hasSum K a x hf
  · by_cases hx : x ∈ F <;> simpa [hx] using h.closed_mean he x
  · intro hmx
    have hmSum : (∑' y, K x y * m y) ≠ ⊤ := by
      apply ne_top_of_le_ne_top hmx
      rw [← h.closed_mean he x]
      exact le_add_self
    have hz : (∑' y, (K x y).toReal * (m y).toReal) - (m x).toReal =
        -(if x ∈ F then 0 else 1 : ℝ) := by
      by_cases hx : x ∈ F <;> simpa [hx] using h.closed_mean_generator he x hmx
    exact hz ▸ generator_hasSum K m x hmSum

/-- Restriction of the sum to the complement follows from the zero boundary.
The formula retains infinite values of the mean on outside states. -/
theorem hitting_mean_sum_over_complement (x : E) :
    let m := sourceFirstHitMean S.transition S.transition_row_sum F
    (∀ y ∈ F, m y = 0) ∧
      (∑' y, S.transition x y * m y) = ∑' y : ↥(Fᶜ : Set E), S.transition x y * m y := by
  have h := (absorption_full_source_theorem _ S.transition_row_sum F).mean_boundary
  refine ⟨h,?_⟩
  symm
  apply tsum_subtype_eq_of_support_subset (s := Fᶜ)
    (f := fun y : E => S.transition x y * sourceFirstHitMean S.transition S.transition_row_sum F y)
  intro y hy
  change y ∉ F
  intro hyF
  exact hy (by simp [h y hyF])

end ProSto.Markov
