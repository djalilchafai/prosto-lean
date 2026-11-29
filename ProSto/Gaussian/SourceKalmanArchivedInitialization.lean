import ProSto.Gaussian.SourceKalmanAllTimePosterior

/-! The commented-out initialization convention in the scalar Kalman exam. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

/-- Extending the state by X₋₁=0 gives exactly the prescribed original
time-zero state and the same state recurrence at the boundary. -/
theorem kalman_archived_minus_one_state {Ω : Type*} (a : ℝ) (W : ℕ → Ω → ℝ) :
    ∃ X : ℤ → Ω → ℝ, X (-1)=0 ∧ (∀ n : ℕ, X n=gaussianARFromInnovations a W n) ∧
      (∀ ω, X 0 ω=a*X (-1) ω+W 0 ω) := by
  let X : ℤ → Ω → ℝ
    | .ofNat n => gaussianARFromInnovations a W n
    | .negSucc _ => 0
  exact ⟨X,rfl,fun _ => rfl,fun ω => by change W 0 ω=a*0+W 0 ω; ring⟩

/-- The initial true variance agrees with the harmonic precision rho² for
positive input variances. The variance form gives zero if either input vanishes. -/
theorem kalman_archived_initial_harmonic_variance (a : ℝ) (s u : ℝ≥0) :
    (kalmanPosteriorVar a s u 0 : ℝ)=(s:ℝ)*u/((s:ℝ)+u) ∧
      (0<s → 0<u → (kalmanPosteriorVar a s u 0 : ℝ)=((s:ℝ)⁻¹+(u:ℝ)⁻¹)⁻¹) ∧
      (s=0 ∨ u=0 → kalmanPosteriorVar a s u 0=0) := by
  constructor
  · simp [kalmanPosteriorVar]
  constructor
  · intro hs hu
    have hs' : 0<(s:ℝ) := hs
    have hu' : 0<(u:ℝ) := hu
    simp only [kalmanPosteriorVar,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add]
    field_simp
    <;> ring
  · rintro (rfl|rfl) <;> simp [kalmanPosteriorVar]

end ProSto.Gaussian
