import ProSto.Markov.SourceExam2425DirichletForced

/-! Repair for stage exam2425-dirichlet-u2a (examen 2024–2025, exercice 2,
solution of question 2, maximum principle): under the killed/stopped-kernel
reading used by the preceding display, `P̂^n(x,∂D) = P_x(τ ≤ n) > 0` for all
large `n`, equivalently `P̂^n(x,D) = P_x(n < τ) < 1` eventually. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Killed-kernel reading of "`P^n(x,∂D) > 0` pour `n` assez grand, donc
`P^n(x,D) < 1`": for `x ∈ D`, eventually `P_x(τ ≤ n) > 0` and `P_x(n < τ) < 1`,
with `P_x(τ ≤ n) + P_x(n < τ) = 1`. -/
theorem source_exam2425_dirichlet_killed_boundary_eventually_positive (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (D : Set E) (hD : D.Finite)
    (hB : (sourceOuterBoundary K D).Finite)
    (hτ : ∀ x ∈ D ∪ sourceOuterBoundary K D,
      ∫⁻ ω, ENat.toENNReal (sourcePathFirstHit (sourceOuterBoundary K D) ω)
        ∂homogeneousMarkovPathMeasure K hrow x < ⊤) (x : D) :
    (∀ n : ℕ, (homogeneousMarkovPathMeasure K hrow x.val)
        {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω ≤ (n : WithTop ℕ)} +
      (homogeneousMarkovPathMeasure K hrow x.val)
        {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω} = 1) ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < (homogeneousMarkovPathMeasure K hrow x.val)
        {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω ≤ (n : WithTop ℕ)} ∧
      ((homogeneousMarkovPathMeasure K hrow x.val)
        {ω | (n : WithTop ℕ) < sourcePathFirstHit (sourceOuterBoundary K D) ω}).toReal < 1 := by
  set B := sourceOuterBoundary K D
  let P := homogeneousMarkovPathMeasure K hrow x.val
  have hmeas (n : ℕ) : MeasurableSet {ω : ℕ → E | (n : WithTop ℕ) < sourcePathFirstHit B ω} := by
    have he : {ω : ℕ → E | (n : WithTop ℕ) < sourcePathFirstHit B ω} =
        ⋂ j ∈ Finset.range (n+1), {ω | ω j ∉ B} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sourcePathFirstHit_survival, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h j hj hjB; exact h ⟨j, by omega, hjB⟩
      · rintro h ⟨j, hj, hjB⟩; exact h j (by omega) hjB
    rw [he]
    exact Finset.measurableSet_biInter _ fun j _ =>
      ((Set.to_countable B).measurableSet.preimage (measurable_pi_apply j)).compl
  have hcompl (n : ℕ) : {ω : ℕ → E | sourcePathFirstHit B ω ≤ (n : WithTop ℕ)} =
      {ω | (n : WithTop ℕ) < sourcePathFirstHit B ω}ᶜ := by
    ext ω; simp
  have hsum (n : ℕ) : P {ω | sourcePathFirstHit B ω ≤ (n : WithTop ℕ)} +
      P {ω | (n : WithTop ℕ) < sourcePathFirstHit B ω} = 1 := by
    rw [hcompl, add_comm, measure_add_measure_compl (hmeas n), measure_univ]
  obtain ⟨-, hev, -⟩ := source_exam2425_dirichlet_boundary_reached_corrected K hrow D hD hB hτ x
  refine ⟨hsum, hev.mono fun n hn => ⟨?_, hn⟩⟩
  have hs := hsum n
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_add] at hs
  change (P {ω | (n : WithTop ℕ) < sourcePathFirstHit B ω}).toReal < 1 at hn
  rw [hs, ENNReal.toReal_one] at hn
  exact lt_irrefl _ hn

end ProSto.Markov
