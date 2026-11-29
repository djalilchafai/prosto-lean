import ProSto.Brownian.WienerSourceCumulativeEquiv

/-! Source convention x0=0: adjacent differences of the augmented position
vector are exactly the inverse cumulative coordinates. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerAugmentedPositions {d n : ℕ} (x : Fin n → Fin d → ℝ) : Fin (n+1) → Fin d → ℝ :=
  Fin.cases 0 x

def sourceWienerAugmentedTimes {n : ℕ} (u : Fin n → ℝ≥0) : Fin (n+1) → ℝ≥0 := Fin.cases 0 u

theorem sourceWienerCumulative_inverse_adjacent (d n : ℕ) (x : Fin n → Fin d → ℝ) (i : Fin n) :
    (sourceWienerCumulative d n).symm x i =
      sourceWienerAugmentedPositions x i.succ-sourceWienerAugmentedPositions x i.castSucc := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero =>
      rw [sourceWienerCumulative_inverse_head]
      change x 0=x 0-0
      simp
    | succ i =>
      rw [sourceWienerCumulative_inverse_difference]
      simp only [sourceWienerAugmentedPositions,← Fin.succ_castSucc,Fin.cases_succ]

theorem sourceWienerAugmentedTimes_strict {n : ℕ} (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) : StrictMono (sourceWienerAugmentedTimes u) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim ((lt_irrefl _) hij)
    | succ j => exact hpos j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge bot_le) hij)
    | succ j => exact hu (Fin.succ_lt_succ_iff.mp hij)

end ProSto.Brownian
