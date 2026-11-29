import ProSto.Markov.SourceFiniteLiouvilleUniquenessK3
import ProSto.Markov.FiniteMarkovBoundedTests

/-! The finite Poisson problem solved by the Liouville property.
Source: `ch-markov.tex`, lines 3602–3622. `P : Matrix E E ℝ` is an actual transition
matrix (nonnegative entries, rows summing to one), irreducible in the source sense,
and `μ` is an actual invariant probability measure on `E` (its singleton masses form
an invariant weight). The source mean `μf = ∑ₓ f(x)μ(x)` is `finiteMarkovMean μ f`,
which equals the integral `∫ f dμ`. -/
open MeasureTheory Matrix
open scoped Matrix ENNReal
set_option linter.deprecated false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Source lines 3602–3603: the generator is `L = P − I`, i.e. `(Lg)(x) = ∑_y P(x,y)g(y) − g(x)`. -/
theorem source_poisson_generator_k3 (P : Matrix E E ℝ) (g : E → ℝ) :
    finiteMarkovGenerator P g = P *ᵥ g - g ∧ finiteMarkovGenerator P = (P - 1).toLin' ∧
    ∀ x, finiteMarkovGenerator P g x = ∑ y, P x y * g y - g x := by
  refine ⟨rfl, finiteMarkovGenerator_eq_toLin'_k3 P, fun x => rfl⟩

/-- The singleton masses of an invariant probability form a left fixed vector of `P`. -/
theorem source_invariant_mass_vector_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x})) :
    (fun x => (μ {x}).toReal) ᵥ* P = fun x => (μ {x}).toReal := by
  ext y
  have hh := congrArg ENNReal.toReal (hInv y)
  change (∑' x, ENNReal.ofReal (P x y) * μ {x}).toReal = (μ {y}).toReal at hh
  rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top μ {x}))] at hh
  simp only [tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pos _ _)] at hh
  rw [← hh]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem row_tsum_p_k3 (P : Matrix E E ℝ) (row : ∀ x, ∑ y, P x y = 1) :
    ∀ x, ∑' y, P x y = 1 := fun x => by simpa only [tsum_fintype] using row x

/-- Source lines 3603–3611: for `P` irreducible on finite `E` with invariant law `μ`,
for every `f : E → ℝ`, `μf = 0` iff the Poisson equation `Lg = f` has a solution
`g : E → ℝ`; moreover any two solutions differ by an additive constant. -/
theorem source_finite_poisson_problem_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (hirr : SourceMatrixIrreducibleK3 P)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x})) (f : E → ℝ) :
    finiteMarkovMean μ f = ∑ x, f x * (μ {x}).toReal ∧
    finiteMarkovMean μ f = ∫ x, f x ∂μ ∧
    (finiteMarkovMean μ f = 0 ↔ ∃ g : E → ℝ, finiteMarkovGenerator P g = f) ∧
    ∀ g g' : E → ℝ, finiteMarkovGenerator P g = f → finiteMarkovGenerator P g' = f →
      ∃ c : ℝ, ∀ x, g x = g' x + c := by
  obtain ⟨z⟩ : Nonempty E := by
    by_contra h; rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ); simp [Set.univ_eq_empty_iff.mpr h] at this
  have hirr' := (sourceMatrixIrreducible_iff_k3 P).1 hirr
  refine ⟨rfl, finiteMarkovMean_eq_integral μ inferInstance f,
    finiteMarkov_poisson_iff_mean_zero P pos (row_tsum_p_k3 P row) hirr' z μ inferInstance hInv f,
    fun g g' hg hg' => finiteMarkov_poisson_unique_mod_constant P pos (row_tsum_p_k3 P row) hirr' z
      g g' (hg.trans hg'.symm)⟩

/-- Source lines 3613–3614: since `μ` is invariant, `μL = 0`; hence `Lg = f` forces `μf = 0`
(this direction needs neither irreducibility nor finiteness of anything beyond `E`). -/
theorem source_poisson_necessary_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x})) :
    (∀ g, finiteMarkovMean μ (finiteMarkovGenerator P g) = 0) ∧
    (∀ g f, finiteMarkovGenerator P g = f → finiteMarkovMean μ f = 0) :=
  ⟨finiteMarkovMean_generator P pos μ inferInstance hInv,
    fun g f h => h ▸ finiteMarkovMean_generator P pos μ inferInstance hInv g⟩

/-- Source lines 3614–3622, the dimension argument for the converse. With `μf = 0`
assumed: Liouville gives `dim ker L = 1`, so `dim Im L = |E| − 1`; since `μL = 0`,
`Im L = (ker Lᵀ)^⊥ ⊆ (ℝμ)^⊥`, the space of `μ`-mean-zero functions, of dimension `|E| − 1`;
thus `Im L = (ℝμ)^⊥`, and there is `g`, unique up to an additive constant, with `Lg = f`.
Here `(ker Lᵀ)^⊥` is the set of `f` with `v ⬝ f = 0` for all `v ∈ ker (Pᵀ − I)`. -/
theorem source_poisson_dimension_argument_k3 (P : Matrix E E ℝ) (pos : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (hirr : SourceMatrixIrreducibleK3 P)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hInv : InvariantENNWeight (realKernelENN P) (fun x => μ {x})) :
    Module.finrank ℝ (LinearMap.ker (finiteMarkovGenerator P)) = 1 ∧
    Module.finrank ℝ (LinearMap.range (finiteMarkovGenerator P)) = Fintype.card E - 1 ∧
    (LinearMap.range (finiteMarkovGenerator P) : Set (E → ℝ)) =
      {f | ∀ v ∈ LinearMap.ker (Pᵀ - 1).toLin', v ⬝ᵥ f = 0} ∧
    {f : E → ℝ | ∀ v ∈ LinearMap.ker (Pᵀ - 1).toLin', v ⬝ᵥ f = 0} ⊆
      {f | (fun x => (μ {x}).toReal) ⬝ᵥ f = 0} ∧
    (∀ f, (fun x => (μ {x}).toReal) ⬝ᵥ f = finiteMarkovMean μ f) ∧
    Module.finrank ℝ (LinearMap.ker (finiteMarkovMean μ)) = Fintype.card E - 1 ∧
    LinearMap.range (finiteMarkovGenerator P) = LinearMap.ker (finiteMarkovMean μ) ∧
    ∀ f, finiteMarkovMean μ f = 0 → ∃ g, finiteMarkovGenerator P g = f ∧
      ∀ g', finiteMarkovGenerator P g' = f → ∃ c : ℝ, ∀ x, g' x = g x + c := by
  obtain ⟨z⟩ : Nonempty E := by
    by_contra h; rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ); simp [Set.univ_eq_empty_iff.mpr h] at this
  have hirr' := (sourceMatrixIrreducible_iff_k3 P).1 hirr
  have hrow' := row_tsum_p_k3 P row
  have hker : Module.finrank ℝ (LinearMap.ker (finiteMarkovGenerator P)) = 1 := by
    rw [finiteMarkovGenerator_eq_toLin'_k3]
    exact ((source_finite_irreducible_at_most_one_invariant_law_k3 P pos row).2 hirr).2 ⟨z⟩ |>.1
  have hrank := LinearMap.finrank_range_add_finrank_ker (finiteMarkovGenerator P)
  rw [Module.finrank_fintype_fun_eq_card] at hrank
  have hrange : Module.finrank ℝ (LinearMap.range (finiteMarkovGenerator P)) = Fintype.card E - 1 := by
    omega
  have heq := finiteMarkovGenerator_range P pos hrow' hirr' z μ inferInstance hInv
  have hmean (f : E → ℝ) : (fun x => (μ {x}).toReal) ⬝ᵥ f = finiteMarkovMean μ f := by
    rw [finiteMarkovMean_apply, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hm : (fun x => (μ {x}).toReal) ∈ LinearMap.ker (Pᵀ - 1).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_transpose, source_invariant_mass_vector_k3 P pos μ hInv, sub_self]
  have hsub : {f : E → ℝ | ∀ v ∈ LinearMap.ker (Pᵀ - 1).toLin', v ⬝ᵥ f = 0} ⊆
      {f | (fun x => (μ {x}).toReal) ⬝ᵥ f = 0} := fun f hf => hf _ hm
  have hperp : (LinearMap.range (finiteMarkovGenerator P) : Set (E → ℝ)) =
      {f | ∀ v ∈ LinearMap.ker (Pᵀ - 1).toLin', v ⬝ᵥ f = 0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩ v hv
      have hv' : v ᵥ* P = v := by
        have := LinearMap.mem_ker.mp hv
        rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
          sub_eq_zero] at this
        exact this
      rw [(source_poisson_generator_k3 P g).1, dotProduct_sub, Matrix.dotProduct_mulVec, hv',
        sub_self]
    · intro f hf
      have : f ∈ LinearMap.ker (finiteMarkovMean μ) := by
        rw [LinearMap.mem_ker, ← hmean]; exact hsub hf
      rw [← heq] at this; exact this
  have hmeanrank : Module.finrank ℝ (LinearMap.ker (finiteMarkovMean μ)) = Fintype.card E - 1 := by
    rw [← heq]; exact hrange
  refine ⟨hker, hrange, hperp, hsub, hmean, hmeanrank, heq, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := (finiteMarkov_poisson_iff_mean_zero P pos hrow' hirr' z μ inferInstance hInv f).1 hf
  exact ⟨g, hg, fun g' hg' => finiteMarkov_poisson_unique_mod_constant P pos hrow' hirr' z g' g
    (hg'.trans hg.symm)⟩

end ProSto.Markov
