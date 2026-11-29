import ProSto.Brownian.ItoSourceIncrementOrthogonality

/-! Actual finite adapted left-endpoint Brownian sums and their Itô
isometry, with arbitrary original-space L2 past coefficients. Partitions
may contain repeated times, and the empty sum is retained. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

def itoSourceElementarySum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, U i ω * (B (τ (i+1)) ω - B (τ i) ω)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSourceElementarySum_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    MemLp (itoSourceElementarySum (fun t ω => B t ω j) τ U n) 2 P := by
  induction n with
  | zero =>
      convert (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P) using 1
      funext ω
      simp [itoSourceElementarySum]
  | succ n ih =>
      have hd := itoSource_random_increment_memLp hB (hτ (Nat.le_succ n)) j (hU n) (hU2 n)
      convert ih.add hd using 1
      funext ω
      simp [itoSourceElementarySum, Finset.sum_range_succ]

lemma itoSourceElementarySum_measurable_at_end
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i)) (n : ℕ) :
    Measurable[F (τ n)] (itoSourceElementarySum (fun t ω => B t ω j) τ U n) := by
  apply Finset.measurable_sum
  intro i hi
  exact (itoSource_random_increment_measurable_at_right hB (hτ (Nat.le_succ i)) j (hU i)).mono
    (F.mono (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))) le_rfl

lemma itoSourceElementarySum_cross_last_zero
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    (∫ ω, itoSourceElementarySum (fun t ω => B t ω j) τ U n ω *
      (U n ω * (B (τ (n+1)) ω j - B (τ n) ω j)) ∂P) = 0 := by
  have hint (i : ℕ) (hi : i ∈ Finset.range n) :=
    itoSource_disjoint_random_increment_orthogonal hB
      (hτ (Nat.le_succ i)) (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      (hτ (Nat.le_succ n)) j (hU i) (hU2 i) (hU n) (hU2 n)
  simp_rw [itoSourceElementarySum, Finset.sum_mul]
  rw [integral_finsetSum (Finset.range n) (fun i hi => (hint i hi).1)]
  exact Finset.sum_eq_zero fun i hi => (hint i hi).2

/-- Finite Itô isometry. Its right-hand side is the elementary energy;
the time×probability identification is a subsequent derived interface. -/
theorem itoSourceElementarySum_isometry
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    (∫ ω, (itoSourceElementarySum (fun t ω => B t ω j) τ U n ω)^2 ∂P) =
      ∑ i ∈ Finset.range n, ((τ (i+1) : ℝ) - (τ i : ℝ)) * ∫ ω, (U i ω)^2 ∂P := by
  induction n with
  | zero => simp [itoSourceElementarySum]
  | succ n ih =>
      let S := itoSourceElementarySum (fun t ω => B t ω j) τ U n
      let D := fun ω => U n ω * (B (τ (n+1)) ω j - B (τ n) ω j)
      have hS : MemLp S 2 P := itoSourceElementarySum_memLp hB j τ hτ U hU hU2 n
      have hD : MemLp D 2 P := itoSource_random_increment_memLp hB (hτ (Nat.le_succ n)) j (hU n) (hU2 n)
      have heq : (fun ω => (itoSourceElementarySum (fun t ω => B t ω j) τ U (n+1) ω)^2) =
          fun ω => S ω ^ 2 + 2 * (S ω * D ω) + D ω ^ 2 := by
        funext ω
        simp only [itoSourceElementarySum, Finset.sum_range_succ, S, D]
        ring
      have hcrossInt : Integrable (fun ω => S ω * D ω) P := hS.integrable_mul hD
      rw [heq, integral_add (f := fun ω => S ω^2 + 2*(S ω*D ω)) (g := fun ω => D ω^2)
        (hS.integrable_sq.add (hcrossInt.const_mul 2)) hD.integrable_sq,
        integral_add (f := fun ω => S ω^2) (g := fun ω => 2*(S ω*D ω)) hS.integrable_sq
          (hcrossInt.const_mul 2), integral_const_mul]
      have hcross : (∫ ω, S ω * D ω ∂P) = 0 := itoSourceElementarySum_cross_last_zero hB j τ hτ U hU hU2 n
      rw [hcross, mul_zero, add_zero]
      change (∫ ω, (itoSourceElementarySum (fun t ω => B t ω j) τ U n ω)^2 ∂P) +
        (∫ ω, (U n ω * (B (τ (n+1)) ω j - B (τ n) ω j))^2 ∂P) = _
      rw [ih, itoSource_random_increment_isometry hB (hτ (Nat.le_succ n)) j (hU n) (hU2 n),
        Finset.sum_range_succ]

end
end ProSto.Brownian
