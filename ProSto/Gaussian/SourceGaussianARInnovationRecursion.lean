import ProSto.Gaussian.SourceGaussianARPrecision
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The Gaussian AR(1) definition in French lines 864–868. The initial
observation is the first random innovation, on the given probability space. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The pathwise scalar AR(1) solution driven by the supplied innovations. -/
def gaussianARFromInnovations {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => ε 0
  | n+1 => fun ω => θ * gaussianARFromInnovations θ ε n ω + ε (n+1) ω

/-- Existence on the original space, explicit innovation sum, finite-dimensional
Gaussianity, and indistinguishability from every solution of the same
almost-sure recursion. The source assumes θ≠0; the construction works for all θ. -/
theorem source_gaussian_ar_innovation_recursion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    X 0 = ε 0 ∧ (∀ n ω, X (n+1) ω = θ * X n ω + ε (n+1) ω) ∧
      (∀ n ω, X n ω = ∑ k ∈ Finset.range (n+1), θ^(n-k) * ε k ω) ∧
      IsGaussianProcess X P ∧ ∀ Y : ℕ → Ω → ℝ, Y 0 =ᵐ[P] ε 0 →
        (∀ n, ∀ᵐ ω ∂P, Y (n+1) ω = θ * Y n ω + ε (n+1) ω) →
        ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω := by
  let X := gaussianARFromInnovations θ ε
  have hstep (n : ℕ) (ω : Ω) : X (n+1) ω = θ * X n ω + ε (n+1) ω := rfl
  refine ⟨rfl,hstep,?_,?_,?_⟩
  · intro n ω
    induction n with
    | zero => simp [gaussianARFromInnovations]
    | succ n ih =>
      change θ * gaussianARFromInnovations θ ε n ω + ε (n+1) ω = _
      rw [ih,Finset.sum_range_succ (f := fun k => θ^(n+1-k)*ε k ω),Finset.mul_sum]
      simp only [Nat.sub_self,pow_zero,one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show n+1-k = (n-k)+1 by omega,pow_succ]
      ring
  · constructor
    intro I
    let n := I.sup id
    let index (i : I) : Fin (n+1) := ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    let L := ContinuousLinearMap.pi (fun i : I =>
      (EuclideanSpace.proj (index i) : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] ℝ))
    have hprefix := (gaussianAR_observation_law_and_precision P θ X ε hi hε
      Filter.EventuallyEq.rfl (fun k => Filter.Eventually.of_forall (hstep k)) n).1.hasGaussianLaw
    exact hprefix.map L
  · intro Y h0 hs
    filter_upwards [h0,ae_all_iff.mpr hs] with ω hω0 hωs
    intro n
    induction n with
    | zero => exact hω0
    | succ n ih => rw [hωs,gaussianARFromInnovations,ih]

end ProSto.Gaussian
