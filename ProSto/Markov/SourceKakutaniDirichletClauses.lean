import ProSto.Markov.DirichletFullSourceTheorem

/-! The finite Dirichlet theorem in French Markov lines 1395–1415,
with the literal point-start probability hypothesis and generator equation. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The measurable event of reaching the boundary has probability one exactly
when the genuine extended first entrance is finite almost surely. -/
theorem dirichlet_exit_probability_one_iff (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]
    (F : Set E) :
    μ {ω | sourcePathFirstHit F ω < ⊤} = 1 ↔ ∀ᵐ ω ∂μ, sourcePathFirstHit F ω ≠ ⊤ := by
  have heq : {ω : ℕ → E | sourcePathFirstHit F ω < ⊤} = ⋃ n : ℕ, (fun ω : ℕ → E => ω n) ⁻¹' F := by
    ext ω
    simp [lt_top_iff_ne_top,sourcePathFirstHit_eq_top_iff]
  have hme : MeasurableSet {ω : ℕ → E | sourcePathFirstHit F ω < ⊤} := heq ▸
    MeasurableSet.iUnion (fun n => (Set.to_countable F).measurableSet.preimage (measurable_pi_apply n))
  change _ ↔ {ω : ℕ → E | sourcePathFirstHit F ω ≠ ⊤} ∈ ae μ
  simpa only [lt_top_iff_ne_top] using (mem_ae_iff_prob_eq_one hme).symm

omit [MeasurableSingletonClass E] [Countable E] in
/-- On the finite closure the generator and boundary equations are precisely
the row-average and boundary-value conditions used by the Dirichlet theorem. -/
theorem dirichlet_solution_iff_generator_boundary (K : E → E → ℝ≥0∞) (D : Set E)
    (g : sourceOuterBoundary K D → ℝ) (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) :
    sourceDirichletSolution K D g u ↔
      (∀ z ∈ D, (∫ w, sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u w
        ∂transitionRowMeasure K z) - sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u z = 0) ∧
      (∀ z : sourceOuterBoundary K D, u ⟨z,Or.inr z.prop⟩ = g z) := by
  constructor
  · exact fun h => ⟨sourceDirichletSolution_generator_zero K D g u h,h.1⟩
  · rintro ⟨hh,hg⟩
    refine ⟨hg,fun z hz => ?_⟩
    simpa [sourceDirichletExtend,hz] using sub_eq_zero.mp (hh z hz)

/-- The boundary is the actual one-step outer boundary. Under the finite,
nonempty domain and boundary hypotheses and point-start probability-one
entrance, the integrable first-hit expectation solves the literal generator
and boundary equations and is uniquely determined by them. -/
theorem dirichlet_probability_representation_unique (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w,K z w = 1)
    (D : Set E) (hD : D.Finite) (hnD : D.Nonempty) (hB : (sourceOuterBoundary K D).Finite)
    (hnB : (sourceOuterBoundary K D).Nonempty)
    (hExit : ∀ x ∈ D ∪ sourceOuterBoundary K D, homogeneousMarkovPathMeasure K hK x
      {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤} = 1)
    (g : sourceOuterBoundary K D → ℝ) :
    let B := sourceOuterBoundary K D
    let A := D ∪ B
    let f : ↥A → ℝ := fun x => ∫ ω, sourceDirichletExitPayoff B g ω ∂homogeneousMarkovPathMeasure K hK x
    B = {y | y ∉ D ∧ ∃ x ∈ D, 0 < K x y} ∧
      (∀ x : ↥A, Integrable (sourceDirichletExitPayoff B g) (homogeneousMarkovPathMeasure K hK x)) ∧
      (∀ z ∈ D, (∫ w, sourceDirichletExtend A f w ∂transitionRowMeasure K z) -
        sourceDirichletExtend A f z = 0) ∧
      (∀ z : ↥B, f ⟨z,Or.inr z.prop⟩ = g z) ∧
      ∀ u : ↥A → ℝ,
        (∀ z ∈ D, (∫ w, sourceDirichletExtend A u w ∂transitionRowMeasure K z) -
          sourceDirichletExtend A u z = 0) →
        (∀ z : ↥B, u ⟨z,Or.inr z.prop⟩ = g z) → u = f := by
  have hfinite x hx := (dirichlet_exit_probability_one_iff (homogeneousMarkovPathMeasure K hK x)
    (sourceOuterBoundary K D)).1 (hExit x hx)
  obtain ⟨hf,hu⟩ := dirich_full_source_theorem K hK D hD hnD hB hnB hfinite g
  obtain ⟨hl,hg⟩ := (dirichlet_solution_iff_generator_boundary K D g _).1 hf
  exact ⟨rfl,fun x => sourceKakutaniFunction_integrable K hK _ hB g x,hl,hg,
    fun u h1 h2 => hu u ((dirichlet_solution_iff_generator_boundary K D g u).2 ⟨h1,h2⟩)⟩

end ProSto.Markov
