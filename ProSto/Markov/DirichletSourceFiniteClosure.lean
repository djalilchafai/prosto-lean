import ProSto.Markov.DirichletSourcePathControl

/-! Source `dirich`: finite-domain zero extensions are bounded, and the
outer-boundary definition makes the generator independent of extensions. -/
open MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Extend data on a source subset by zero. -/
def sourceDirichletExtend (A : Set E) (f : A → ℝ) (x : E) : ℝ :=
  by classical exact if hx : x ∈ A then f ⟨x,hx⟩ else 0

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Finiteness derives the global bound required by the source DCT argument. -/
theorem sourceDirichletExtend_bounded (A : Set E) (hA : A.Finite) (f : A → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sourceDirichletExtend A f x‖ ≤ C := by
  classical
  letI : Finite A := hA.to_subtype
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : A => ‖f x‖)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x
  unfold sourceDirichletExtend
  split_ifs with hx
  · exact (hC (Set.mem_range_self ⟨x,hx⟩)).trans (le_max_right _ _)
  · simp

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Every positive outgoing edge from D ends in its literal closure. -/
theorem sourceOuterBoundary_row_support (K : E → E → ℝ≥0∞) (D : Set E)
    (x : E) (hx : x ∈ D) (y : E) (hy : y ∉ D ∪ sourceOuterBoundary K D) :
    K x y = 0 := by
  by_contra h
  have hnot : y ∉ D := fun hyD => hy (Or.inl hyD)
  exact hy (Or.inr ⟨hnot,x,hx,pos_iff_ne_zero.mpr h⟩)

/-- Consequently Pf on D depends only on values on D union its boundary. -/
theorem sourceDirichlet_row_integral_congr (K : E → E → ℝ≥0∞) (D : Set E)
    (x : E) (hx : x ∈ D) (f g : E → ℝ)
    (he : ∀ y ∈ D ∪ sourceOuterBoundary K D, f y = g y) :
    (∫ y, f y ∂transitionRowMeasure K x) = ∫ y, g y ∂transitionRowMeasure K x := by
  apply integral_congr_ae
  apply ae_iff_of_countable.mpr
  intro y hy
  have hm : y ∈ D ∪ sourceOuterBoundary K D := by
    by_contra hn
    have hz := sourceOuterBoundary_row_support K D x hx y hn
    apply hy
    rw [source_transitionRowMeasure_singleton, hz]
  exact he y hm

end ProSto.Markov
