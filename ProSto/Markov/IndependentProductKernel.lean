import ProSto.Markov.EstimPFullSourceTheorem
import ProSto.Markov.PeriodSourceTheorem

/-! Source `cv-aper`: the independent product matrix, its powers and its
invariant product probability. All identities are derived on the original
countable state space, with infinity-preserving sums. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def independentProductKernel (K : E → E → ℝ≥0∞) (a b : E×E) : ℝ≥0∞ :=
  K a.1 b.1 * K a.2 b.2

def independentProductWeight (π ρ : E → ℝ≥0∞) (a : E×E) : ℝ≥0∞ := π a.1 * ρ a.2

theorem independentProduct_tsum (f g : E → ℝ≥0∞) :
    (∑' p : E×E, f p.1*g p.2) = (∑' x, f x)*(∑' y, g y) := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  exact ENNReal.tsum_mul_right

theorem independentProductKernel_row_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y=1) (a : E×E) :
    ∑' b, independentProductKernel K a b=1 := by
  unfold independentProductKernel
  rw [independentProduct_tsum (K a.1) (K a.2), hK, hK, one_mul]

theorem independentProductKernel_power (K : E → E → ℝ≥0∞) (n : ℕ) (a b : E×E) :
    countableKernelPower (independentProductKernel K) n a b =
      countableKernelPower K n a.1 b.1 * countableKernelPower K n a.2 b.2 := by
  induction n generalizing b with
  | zero =>
    rcases a with ⟨a₁,a₂⟩
    rcases b with ⟨b₁,b₂⟩
    by_cases h₁ : a₁=b₁ <;> by_cases h₂ : a₂=b₂ <;>
      simp [countableKernelPower, Prod.mk.injEq, h₁, h₂]
  | succ n ih =>
    change (∑' c : E×E, countableKernelPower (independentProductKernel K) n a c * independentProductKernel K c b) = _
    simp_rw [ih]
    calc
      _=∑' c : E×E, (countableKernelPower K n a.1 c.1*K c.1 b.1)*
          (countableKernelPower K n a.2 c.2*K c.2 b.2) := by
        apply tsum_congr
        intro c
        dsimp [independentProductKernel]
        ring
      _=(∑' x, countableKernelPower K n a.1 x*K x b.1)*
          (∑' y, countableKernelPower K n a.2 y*K y b.2) := independentProduct_tsum (fun x => countableKernelPower K n a.1 x*K x b.1)
            (fun y => countableKernelPower K n a.2 y*K y b.2)
      _=_ := rfl

theorem independentProductWeight_sum (π ρ : E → ℝ≥0∞) (hπ : ∑' x, π x=1) (hρ : ∑' x, ρ x=1) :
    ∑' a, independentProductWeight π ρ a=1 := by
  unfold independentProductWeight
  rw [independentProduct_tsum π ρ, hπ, hρ, one_mul]

theorem independentProductWeight_invariant (K : E → E → ℝ≥0∞)
    (π ρ : E → ℝ≥0∞) (hπ : InvariantENNWeight K π) (hρ : InvariantENNWeight K ρ) :
    InvariantENNWeight (independentProductKernel K) (independentProductWeight π ρ) := by
  intro b
  calc
    _=∑' a : E×E, (K a.1 b.1*π a.1)*(K a.2 b.2*ρ a.2) := by
      apply tsum_congr
      intro a
      dsimp [independentProductKernel, independentProductWeight]
      ring
    _=(∑' x, K x b.1*π x)*(∑' y, K y b.2*ρ y) := independentProduct_tsum (fun x => K x b.1*π x) (fun y => K y b.2*ρ y)
    _=independentProductWeight π ρ b := by rw [hπ b.1,hρ b.2]; rfl

/-- The source product-chain irreducibility step: choose one common large
positive time supplied by the original period-one theorem. -/
theorem independentProductKernel_irreducible_of_eventualPositive
    (K : E → E → ℝ≥0∞)
    (hpos : ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower K n x y) :
    ∀ a b : E×E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower (independentProductKernel K) n a b := by
  intro a b
  obtain ⟨r₁,h₁⟩ := hpos a.1 b.1
  obtain ⟨r₂,h₂⟩ := hpos a.2 b.2
  refine ⟨max r₁ r₂+1, by omega, ?_⟩
  rw [independentProductKernel_power]
  apply ENNReal.mul_pos
  · exact (h₁ _ (by omega)).ne'
  · exact (h₂ _ (by omega)).ne'

/-- Invariant product probability plus derived irreducibility give actual
product recurrence/finite return means, as in the printed argument. -/
theorem independentProductKernel_positiveRecurrent_of_eventualPositive
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y=1)
    (hpos : ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower K n x y)
    (π : E → ℝ≥0∞) (hπ : InvariantENNWeight K π) (hπsum : ∑' x, π x=1) :
    CanonicalKernelRecurrent (independentProductKernel K) (independentProductKernel_row_sum K hK) ∧
    ∀ a : E×E, canonicalMeanReturnTime (independentProductKernel K) (independentProductKernel_row_sum K hK) a<⊤ := by
  have hh := irreducible_invariantProbability_positiveRecurrent (independentProductKernel K)
    (independentProductKernel_row_sum K hK) (independentProductWeight π π)
    (independentProductWeight_invariant K π π hπ hπ) (independentProductWeight_sum π π hπsum hπsum)
    (independentProductKernel_irreducible_of_eventualPositive K hpos)
  exact ⟨hh.1, fun a => (hh.2 a).1⟩

end ProSto.Markov
