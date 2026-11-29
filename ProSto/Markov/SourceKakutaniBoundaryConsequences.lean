import ProSto.Markov.ArchivedKakutaniGraphMaximum

/-! The extension, sign, boundary-data and boundedness clauses in the French
Kakutani discussion, lines 1424–1430 and 1435–1438. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- An arbitrary extension of data from the closure gives exactly the
same generator on D as the zero extension. -/
theorem dirichlet_generator_independent_extension (K : E → E → ℝ≥0∞) (D : Set E)
    (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ) (v : E → ℝ)
    (hv : ∀ y : ↥(D ∪ sourceOuterBoundary K D), v y = u y) (x : E) (hx : x ∈ D) :
    (∫ y, v y ∂transitionRowMeasure K x) - v x =
      (∫ y, sourceDirichletExtend (D ∪ sourceOuterBoundary K D) u y ∂transitionRowMeasure K x) -
        u ⟨x,Or.inl hx⟩ := by
  have he : ∀ y ∈ D ∪ sourceOuterBoundary K D, v y = sourceDirichletExtend _ u y := by
    intro y hy
    simpa [sourceDirichletExtend,hy] using hv ⟨y,hy⟩
  rw [sourceDirichlet_row_integral_congr K D x hx _ _ he,hv ⟨x,Or.inl hx⟩]

/-- The first-hit expectation is harmonic with the prescribed boundary
values, bounded throughout its finite domain, and inherits either weak or
strict boundary signs, as well as identically zero data. -/
theorem kakutani_boundary_sign_and_boundedness (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w,K z w = 1)
    (D : Set E) (hD : D.Finite) (hnD : D.Nonempty) (hB : (sourceOuterBoundary K D).Finite)
    (hnB : (sourceOuterBoundary K D).Nonempty)
    (hExit : ∀ x ∈ D ∪ sourceOuterBoundary K D, homogeneousMarkovPathMeasure K hK x
      {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤} = 1)
    (g : sourceOuterBoundary K D → ℝ) :
    let B := sourceOuterBoundary K D
    let A := D ∪ B
    let f : ↥A → ℝ := fun x => sourceKakutaniFunction K hK B g x
    sourceDirichletSolution K D g f ∧
    (∀ u : ↥A → ℝ, ∃ c : ℝ, ∀ x, ‖u x‖ ≤ c) ∧
    ((∀ y, g y = 0) → ∀ x, f x = 0) ∧
    ((∀ y, 0 ≤ g y) → ∀ x, 0 ≤ f x) ∧ ((∀ y, g y ≤ 0) → ∀ x, f x ≤ 0) ∧
    ((∀ y, 0 < g y) → ∀ x, 0 < f x) ∧ ((∀ y, g y < 0) → ∀ x, f x < 0) := by
  classical
  let B := sourceOuterBoundary K D
  let A := D ∪ B
  let f : ↥A → ℝ := fun x => sourceKakutaniFunction K hK B g x
  have hfin z hz := (dirichlet_exit_probability_one_iff (homogeneousMarkovPathMeasure K hK z) B).mp (hExit z hz)
  have hf : sourceDirichletSolution K D g f := (dirich_full_source_theorem K hK D hD hnD hB hnB hfin g).1
  letI : Fintype ↥B := hB.fintype
  letI : Nonempty ↥B := hnB.to_subtype
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
  have hbound (x : ↥A) := archived_dirichlet_maximum_principle K hK D hD hB hExit g f hf
    (g l) (g r) (fun y => ⟨hl y (Finset.mem_univ _),hr y (Finset.mem_univ _)⟩) x
  refine ⟨hf,?_,fun h x => le_antisymm ((hbound x).2.trans (h r).le) ((h l).ge.trans (hbound x).1),
    fun h x => (h l).trans (hbound x).1,fun h x => (hbound x).2.trans (h r),
    fun h x => (h l).trans_le (hbound x).1,fun h x => (hbound x).2.trans_lt (h r)⟩
  intro u
  obtain ⟨c,_,hc⟩ := sourceDirichletExtend_bounded A (hD.union hB) u
  exact ⟨c,fun x => by simpa [sourceDirichletExtend,x.prop] using hc x⟩

end ProSto.Markov
