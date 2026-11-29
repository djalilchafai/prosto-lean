import ProSto.Markov.SourceKakutaniDirichletClauses
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! The active linear-system and Monte Carlo observations in the French
Kakutani discussion, Markov lines 1431–1434. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The equations have only finitely many unknowns. Each interior row is a
finite linear combination with the actual transition coefficients. The unique
solution is given by the first-boundary-hit payoff expectation. -/
theorem kakutani_finite_linear_system (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y,K x y = 1)
    (D : Set E) (hD : D.Finite) (hnD : D.Nonempty) (hB : (sourceOuterBoundary K D).Finite)
    (hnB : (sourceOuterBoundary K D).Nonempty)
    (hExit : ∀ x ∈ D ∪ sourceOuterBoundary K D, homogeneousMarkovPathMeasure K hK x
      {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤} = 1)
    (g : sourceOuterBoundary K D → ℝ) :
    let B := sourceOuterBoundary K D
    let A := D ∪ B
    letI : Fintype ↥A := (hD.union hB).fintype
    let eqns := fun u : ↥A → ℝ =>
      (∀ (x : E) (hx : x ∈ D), ∑ y : ↥A, (K x y).toReal * u y = u ⟨x,Or.inl hx⟩) ∧
      (∀ y : ↥B, u ⟨y,Or.inr y.prop⟩ = g y)
    let f : ↥A → ℝ := fun x => ∫ ω, sourceDirichletExitPayoff B g ω ∂homogeneousMarkovPathMeasure K hK x
    eqns f ∧ ∀ u, eqns u → u = f := by
  classical
  let B := sourceOuterBoundary K D
  let A := D ∪ B
  letI : Fintype ↥A := (hD.union hB).fintype
  have hrow (u : ↥A → ℝ) (x : E) : (∫ y, sourceDirichletExtend A u y ∂transitionRowMeasure K x) =
      ∑ y : ↥A, (K x y).toReal * u y := by
    let := transitionRowMeasure_isProbability K hK x
    obtain ⟨c,_,hc⟩ := sourceDirichletExtend_bounded A (hD.union hB) u
    have hi : Integrable (sourceDirichletExtend A u) (transitionRowMeasure K x) :=
      (integrable_const c).mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ hc)
    rw [integral_countable hi]
    simp only [Measure.real,source_transitionRowMeasure_singleton,smul_eq_mul]
    rw [← tsum_subtype_eq_of_support_subset (s := A) (f := fun y => (K x y).toReal * sourceDirichletExtend A u y)
      (by intro y hy; by_contra hn; exact hy (by simp [sourceDirichletExtend,hn]))]
    simp [tsum_fintype,sourceDirichletExtend]
  have hf z hz := (dirichlet_exit_probability_one_iff (homogeneousMarkovPathMeasure K hK z) B).mp (hExit z hz)
  obtain ⟨hsol,hu⟩ := dirich_full_source_theorem K hK D hD hnD hB hnB hf g
  refine ⟨⟨fun x hx => (hrow _ x).symm.trans (hsol.2 x hx),hsol.1⟩,?_⟩
  rintro u ⟨h1,h2⟩
  exact hu u ⟨h2,fun x hx => (hrow u x).trans (h1 x hx)⟩

/-- On the explicitly constructed countable product of independent
point-start trajectories, averaging the actual first-boundary-hit payoffs
converges almost surely to the Kakutani solution at the chosen start. -/
theorem kakutani_monte_carlo_consistency (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y,K x y = 1)
    (F : Set E) (hF : F.Finite) (g : F → ℝ) (x : E) :
    let μ := homogeneousMarkovPathMeasure K hK x
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, sourceDirichletExitPayoff F g (w i)) / n)
      atTop (𝓝 (sourceKakutaniFunction K hK F g x)) := by
  let μ := homogeneousMarkovPathMeasure K hK x
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let H := sourceDirichletExitPayoff F g
  let X := fun n (w : ℕ → ℕ → E) => H (w n)
  have hm : Measurable H := measurable_sourceDirichletExitPayoff F g
  have hcoord (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).hasLaw
  have hl (i : ℕ) : HasLaw (X i) (μ.map H) P :=
    (show HasLaw H (μ.map H) μ from ⟨hm.aemeasurable,rfl⟩).comp (hcoord i)
  have hind : iIndepFun X P := iIndepFun_infinitePi (X := fun _ : ℕ => H) (fun _ => hm)
  have hi : Integrable (X 0) P := (hcoord 0).integrable_comp (sourceKakutaniFunction_integrable K hK F hF g x)
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hl i).aemeasurable,(hl 0).aemeasurable,(hl i).map_eq.trans (hl 0).map_eq.symm⟩
  have h := strong_law_ae_real X hi (fun _ _ hne => hind.indepFun hne) hd
  have he : (∫ w, X 0 w ∂P) = sourceKakutaniFunction K hK F g x :=
    (hcoord 0).integral_comp hm.aestronglyMeasurable
  rw [he] at h
  exact h

end ProSto.Markov
