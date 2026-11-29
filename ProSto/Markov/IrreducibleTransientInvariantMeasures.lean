import ProSto.Markov.InvariantProbabilityPositiveRecurrence

/-!
# Invariant measures in the irreducible transient case

Source: `ch-markov.tex:inv-irr`, transient branch, lines 1881–1888. Actual
self-return probabilities below one give finite incoming Green potentials by
the derived chain model. The source dominated-convergence argument excludes
finite nonzero invariant measures. Thus there is no invariant probability,
and a finite state space is impossible. The invariant-cone examples cited
in the source are separate; this module does not claim those examples.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The source's transient-kernel condition, on actual self-return
probabilities of the constructed chain. -/
def CanonicalKernelTransient (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) : Prop :=
  ∀ x : E, canonicalReturnProbability K hK x x < 1

/-- The transient infinite-mass/no-probability/infinite-space conclusions
of `inv-irr`, with no model identities or Green bounds assumed. -/
theorem irreducible_transient_invariant_measures [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (htransient : CanonicalKernelTransient K hK) (x₀ : E) :
    (∀ μ : E → ℝ≥0∞, InvariantENNWeight K μ → (∃ z, 0 < μ z) → (∑' y, μ y) = ⊤) ∧
      (¬ ∃ π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1) ∧ Infinite E := by
  have hmass : ∀ μ : E → ℝ≥0∞, InvariantENNWeight K μ →
      (∃ z, 0 < μ z) → (∑' y, μ y) = ⊤ := by
    intro μ hμ hnonzero
    exact invariantWeight_total_eq_top_of_green_finite K hK μ hμ hnonzero hirr
      (fun x y => canonicalGreen_incoming_finite_of_returnProbability_lt_one K hK y
        (htransient y) x)
  have hNo : ¬ ∃ π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1 := by
    rintro ⟨π, hπ, hsum⟩
    have hnonzero := (probabilityENNWeight_finite_nonzero π hsum).2
    have htop := hmass π hπ hnonzero
    rw [hsum] at htop
    exact (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) htop
  refine ⟨hmass, hNo, ?_⟩
  apply not_finite_iff_infinite.mp
  intro hfinite
  let : Finite E := hfinite
  have hmean := canonicalMeanReturnTime_lt_top_of_finite K hK hirr x₀
  exact hNo ((irreducible_exists_invariantProbability_iff_finite_meanReturn K hK hirr).mpr ⟨x₀, hmean⟩)

end ProSto.Markov
