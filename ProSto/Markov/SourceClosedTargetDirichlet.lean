import ProSto.Markov.DirichletFullSourceTheorem
import ProSto.Markov.SourceAbsorptionLeastSolutions

/-! The closed-target Dirichlet example and its archived comparison remark,
French Markov lines 1447–1449. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- On the complement of a closed target the actual hitting probability
solves Dirichlet's equations with data one on the true outer boundary.
Neither the complement nor its boundary needs to be finite. -/
theorem closed_target_hitting_dirichlet_solution (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w,K z w=1)
    (F : Set E) (hc : sourceKernelClassClosed K hK F) :
    let D := Fᶜ
    let B := sourceOuterBoundary K D
    let a := sourceFirstHitProbability K hK F
    B ⊆ F ∧ sourceDirichletSolution K D (fun _ => 1) (fun x => (a x).toReal) := by
  classical
  let D := Fᶜ
  let B := sourceOuterBoundary K D
  let a := sourceFirstHitProbability K hK F
  have h := absorption_full_source_theorem K hK F
  have hB : B ⊆ F := fun _ hy => by simpa only [D,Set.notMem_compl_iff] using hy.1
  refine ⟨hB,fun y => by simp [h.probability_boundary _ (hB y.prop)],?_⟩
  intro x hx
  let := transitionRowMeasure_isProbability K hK x
  have hint : Integrable (fun z => (a z).toReal) (transitionRowMeasure K x) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simpa [a,Real.norm_eq_abs,ENNReal.toReal_nonneg] using
          (ENNReal.toReal_mono ENNReal.one_ne_top (h.probability_le_one z)))
  have he := sourceDirichlet_row_integral_congr K D x hx
    (sourceDirichletExtend (D ∪ B) (fun z => (a z).toReal)) (fun z => (a z).toReal)
    (fun z hz => by
      change z ∈ D ∪ B at hz
      simp only [sourceDirichletExtend,dif_pos hz])
  rw [he,integral_countable hint]
  simp only [Measure.real,source_transitionRowMeasure_singleton,smul_eq_mul]
  exact sub_eq_zero.mp (h.closed_probability_generator ((closedSet_iff_no_exit_edge K hK F).1 hc) x)

/-- Comparison with nonnegative superharmonic majorants on the domain gives
the claimed minimality. Values off the closure are immaterial. This proof
compares every finite-horizon hitting function and then passes to the limit. -/
theorem archived_closed_target_dirichlet_comparison (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w,K z w=1)
    (F : Set E) (v : E → ℝ≥0∞)
    (hb : ∀ y ∈ sourceOuterBoundary K Fᶜ, 1 ≤ v y)
    (hs : ∀ x ∈ Fᶜ, ∑' y, K x y * v y ≤ v x) :
    ∀ x ∈ Fᶜ ∪ sourceOuterBoundary K Fᶜ, sourceFirstHitProbability K hK F x ≤ v x := by
  classical
  let A := Fᶜ ∪ sourceOuterBoundary K Fᶜ
  have hfin (n : ℕ) : ∀ x ∈ A, finiteHittingRecurrence K F n x ≤ v x := by
    induction n with
    | zero =>
      intro x hx
      rw [finiteHittingRecurrence_atZero]
      split_ifs with h
      · exact hb x (hx.resolve_left (fun hc => hc h))
      · exact zero_le
    | succ n ih =>
      intro x hx
      by_cases h : x ∈ F
      · rw [finiteHittingRecurrence_onTarget K F _ x h]
        exact hb x (hx.resolve_left (fun hc => hc h))
      · rw [finiteHittingRecurrence_step K F _ x h]
        refine (ENNReal.tsum_le_tsum (fun y => ?_)).trans (hs x h)
        by_cases hy : y ∈ A
        · exact mul_le_mul_right (ih y hy) _
        · simp [sourceOuterBoundary_row_support K Fᶜ x h y hy]
  intro x hx
  rw [sourceFirstHitProbability_eq_eventual,eventualHittingProbability,
    homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence K hK F (Set.to_countable F).measurableSet]
  exact iSup_le (fun n => hfin n x hx)

end ProSto.Markov
