import ProSto.Markov.MarkovGeneratorFullSourceTheorem

/-! Literal generator-martingale and Doob-decomposition clauses, Markov
lines 1314–1334, with the predictability of the displayed compensator. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The source row law νPⁿ gives precisely the original-space L¹ condition. -/
theorem generator_marginal_integrability_iff (S : SourceMarkovProcess Ω E) (f : E → ℝ) :
    (∀ n, Integrable f (sourceMarkovMarginalLaw S n)) ↔
      ∀ n, Integrable (fun ω => f (S.trajectory ω n)) S.measure := by
  apply forall_congr'
  intro n
  rw [sourceMarkovMarginalLaw_eq_actual]
  exact integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (sourceMarkovProcess_coordinate_measurable S n).aemeasurable

/-- The explicit compensated process and its predictable finite-sum term on
the natural filtration of the actual process. -/
theorem generator_martingale_and_predictable_sum (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (h : ∀ n, Integrable f (sourceMarkovMarginalLaw S n)) :
    let X := fun n ω => S.trajectory ω n
    let L := fun x => sourceMarkovTransitionAverage S f x - f x
    let A := fun n ω => ∑ k ∈ Finset.range n, L (X k ω)
    let M := fun n ω => f (X n ω) - f (X 0 ω) - A n ω
    Martingale M (sourceMarkovProcessFiltration S) S.measure ∧
      M 0 = 0 ∧ A 0 = 0 ∧ (∀ n, StronglyMeasurable[sourceMarkovProcessFiltration S n] (A (n+1))) ∧
      (∀ n ω, f (X n ω) = f (X 0 ω) + M n ω + A n ω) := by
  let H := markovGenerator_full_source_theorem S f h
  refine ⟨H.1,H.2.1,by funext ω; simp,?_,H.2.2.1⟩
  intro n
  dsimp only
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_fun_sum
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (measurable_of_countable (fun x => sourceMarkovTransitionAverage S f x - f x)).comp
    ((sourceMarkovProcess_coordinate_adapted S k).mono ((sourceMarkovProcessFiltration S).mono hk') le_rfl)

/-- The pointwise generator signs are equivalent to the corresponding
transition inequalities, and yield all three source martingale statements. -/
theorem generator_sign_martingale_types (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (h : ∀ n, Integrable f (sourceMarkovMarginalLaw S n)) :
    let Pf := sourceMarkovTransitionAverage S f
    let L := fun x => Pf x - f x
    let F := fun n ω => f (S.trajectory ω n)
    ((∀ x, L x = 0) ↔ ∀ x, Pf x = f x) ∧
    ((∀ x, L x = 0) → Martingale F (sourceMarkovProcessFiltration S) S.measure) ∧
    ((∀ x, 0 ≤ L x) ↔ ∀ x, f x ≤ Pf x) ∧
    ((∀ x, 0 ≤ L x) → Submartingale F (sourceMarkovProcessFiltration S) S.measure) ∧
    ((∀ x, L x ≤ 0) ↔ ∀ x, Pf x ≤ f x) ∧
    ((∀ x, L x ≤ 0) → Supermartingale F (sourceMarkovProcessFiltration S) S.measure) := by
  obtain ⟨_,_,_,_,hm,hs,hu⟩ := markovGenerator_full_source_theorem S f h
  dsimp only
  exact ⟨forall_congr' (fun _ => sub_eq_zero),fun h0 => hm (fun x => sub_eq_zero.mp (h0 x)),
    forall_congr' (fun _ => sub_nonneg),fun h0 => hs (fun x => sub_nonneg.mp (h0 x)),
    forall_congr' (fun _ => sub_nonpos),fun h0 => hu (fun x => sub_nonpos.mp (h0 x))⟩

end ProSto.Markov
