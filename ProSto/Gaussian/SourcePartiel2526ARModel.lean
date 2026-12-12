import ProSto.Gaussian.SourceGaussianARInnovationRecursion

/-!
# Partiel 2025/2026, exercise 1: the Gaussian AR(1) model (statement lines 100–110)

Source: `partiel-prosto-2025-2026.tex`, lines 100–110: "Le processus AR(1)
gaussien est la suite `(X_n)` définie par `X_{n+1} = θ X_n + ε_{n+1}` où `θ` est
un réel fixé, `(ε_n)` v.a. i.i.d. de loi `N(0,1)`, et `X_0 = ε_0`. C'est une
marche aléatoire gaussienne quand `θ = 1`." (The commented closed form on
line 106 is not part of the course and is not used to define anything.)

The definition is well posed on the original probability space: the process
`gaussianARFromInnovations θ ε` satisfies `X_0 = ε_0` and the recursion, every
other solution of the recursion is indistinguishable from it, and it is a
Gaussian process. For `θ = 1`, `X_n = ε_0 + ε_1 + ⋯ + ε_n`: a random walk
started at `ε_0 ∼ N(0,1)` with i.i.d. `N(0,1)` increments
`X_{n+1} - X_n = ε_{n+1}`.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem source_partiel2526_ar_model {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    (X 0 = ε 0 ∧ (∀ n ω, X (n + 1) ω = θ * X n ω + ε (n + 1) ω) ∧
      IsGaussianProcess X P ∧
      ∀ Y : ℕ → Ω → ℝ, Y 0 =ᵐ[P] ε 0 →
        (∀ n, ∀ᵐ ω ∂P, Y (n + 1) ω = θ * Y n ω + ε (n + 1) ω) →
        ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω) ∧
    (θ = 1 →
      (∀ n ω, X n ω = ∑ k ∈ Finset.range (n + 1), ε k ω) ∧
      (∀ n ω, X (n + 1) ω - X n ω = ε (n + 1) ω) ∧
      HasLaw (X 0) (gaussianReal 0 1) P ∧
      iIndepFun (fun k ω => X (k + 1) ω - X k ω) P ∧
      (∀ k, HasLaw (fun ω => X (k + 1) ω - X k ω) (gaussianReal 0 1) P) ∧
      iIndepFun (fun k => if k = 0 then X 0 else fun ω => X k ω - X (k - 1) ω) P) := by
  intro X
  simp only [X]
  obtain ⟨h0, hrec, hsum, hG, huniq⟩ := source_gaussian_ar_innovation_recursion P θ ε hi hε
  refine ⟨⟨h0, hrec, hG, huniq⟩, fun hθ => ?_⟩
  subst hθ
  have hinc : ∀ n ω, gaussianARFromInnovations 1 ε (n + 1) ω -
      gaussianARFromInnovations 1 ε n ω = ε (n + 1) ω := fun n ω => by
    rw [hrec]; ring
  have hincf : (fun k ω => gaussianARFromInnovations 1 ε (k + 1) ω -
      gaussianARFromInnovations 1 ε k ω) = fun k => ε (k + 1) := by
    funext k ω; exact hinc k ω
  have hD : (fun k => if k = 0 then gaussianARFromInnovations 1 ε 0 else
      fun ω => gaussianARFromInnovations 1 ε k ω - gaussianARFromInnovations 1 ε (k - 1) ω) = ε := by
    funext k ω
    rcases k with _ | k
    · simp [h0]
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hinc k ω
  refine ⟨fun n ω => by rw [hsum]; simp, hinc, by rw [h0]; exact hε 0, ?_, ?_, by rw [hD]; exact hi⟩
  · rw [hincf]; exact hi.precomp (Nat.succ_injective)
  · intro k
    rw [show (fun ω => gaussianARFromInnovations 1 ε (k + 1) ω -
      gaussianARFromInnovations 1 ε k ω) = ε (k + 1) from funext (hinc k)]
    exact hε (k + 1)

end ProSto.Gaussian
