import ProSto.Markov.KernelIteratesAndPaths
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.CountableKernelLawAction

/-!
# Full source Metropolis–Hastings kernel theorem

Source: `ch-markov.tex:mhP`, with the original positive target masses and
symmetric proposal support fixed in the preceding paragraph. Both diagonal
and zero-proposal conventions are the source ones. Aperiodicity transfers
statewise through actual return sets, without an extra irreducibility input.
-/
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E]

theorem metropolis_source_power_positive_of_proposal
    (μ : E → ℝ) (R : E → E → ℝ) (hμ : ∀ x, 0 < μ x)
    (hR : ∀ x y, 0 ≤ R x y) (hrow : ∀ x, ∑' y, R x y = 1)
    (hsupp : ∀ x y, R x y = 0 ↔ R y x = 0)
    (n : ℕ) (x y : E) (hp : 0 < realKernelPower R n x y) :
    0 < realKernelPower (mhHastingsEntry μ R) n x y := by
  have hP (a b : E) : 0 ≤ mhHastingsEntry μ R a b :=
    (mhHastingsEntry_stochastic_row μ R hμ hR hrow a).1 b
  have hProw (a : E) : ∑' b, mhHastingsEntry μ R a b = 1 :=
    (mhHastingsEntry_stochastic_row μ R hμ hR hrow a).2.2
  have hrpow := realKernelPower_bounds_and_convolution_summable R hR hrow
  have hppow := realKernelPower_bounds_and_convolution_summable (mhHastingsEntry μ R) hP hProw
  have he := (realKernelPower_pos_iff_countableKernelPower_pos R hR hrpow.2 n x y).mp hp
  have hpath := positive_transition_sequence_of_iterate_pos R n x y he
  have hpseq := metropolis_sequence_of_proposal_sequence μ R hμ hR hrow hsupp hpath
  exact (realKernelPower_pos_iff_countableKernelPower_pos
    (mhHastingsEntry μ R) hP hppow.2 n x y).mpr
      (iterate_pos_of_positive_transition_sequence _ hpseq)

/-- Source aperiodicity transfer, even for reducible proposals. -/
theorem metropolis_source_aperiodic_of_proposal
    (μ : E → ℝ) (R : E → E → ℝ) (hμ : ∀ x, 0 < μ x)
    (hR : ∀ x y, 0 ≤ R x y) (hrow : ∀ x, ∑' y, R x y = 1)
    (hsupp : ∀ x y, R x y = 0 ↔ R y x = 0)
    (haper : ∀ x, sourceKernelPeriod R x = 1) :
    ∀ x, sourceKernelPeriod (mhHastingsEntry μ R) x = 1 := by
  intro x
  have hrne : (PositiveRealReturnTime R x).Nonempty := by
    by_contra h
    have hz := sourceKernelPeriod_zero_of_no_returns R x h
    rw [haper x] at hz
    norm_num at hz
  have hpne : (PositiveRealReturnTime (mhHastingsEntry μ R) x).Nonempty := by
    obtain ⟨n, hn⟩ := hrne
    exact ⟨n, hn.1, metropolis_source_power_positive_of_proposal μ R hμ hR hrow hsupp n x x hn.2⟩
  have hdivP := (sourceKernelPeriod_gcd_of_nonempty (mhHastingsEntry μ R) x hpne _).mpr dvd_rfl
  have hd : sourceKernelPeriod (mhHastingsEntry μ R) x ∣ sourceKernelPeriod R x := by
    apply (sourceKernelPeriod_gcd_of_nonempty R x hrne _).mp
    intro n hn
    exact hdivP n ⟨hn.1, metropolis_source_power_positive_of_proposal μ R hμ hR hrow hsupp n x x hn.2⟩
  rw [haper x] at hd
  exact Nat.dvd_one.mp hd

/-- All three main source items, including actual invariant law and the
independent irreducibility/aperiodicity implications. -/
theorem metropolisHastings_full_source_theorem
    (μ : E → ℝ) (R : E → E → ℝ)
    (hμ : ∀ x, 0 < μ x) (hμlaw : HasSum μ 1)
    (hR : ∀ x y, 0 ≤ R x y) (hrow : ∀ x, HasSum (R x) 1)
    (hsupp : ∀ x y, R x y = 0 ↔ R y x = 0) :
    let P := mhHastingsEntry μ R
    (∀ x, HasSum (P x) 1 ∧ ∀ y, 0 ≤ P x y) ∧
    (∀ x y, μ x * P x y = μ y * P y x) ∧
    sourceKernelLawAction P μ = μ ∧
    HasSum μ 1 ∧
    (RealKernelIrreducible R → RealKernelIrreducible P) ∧
    ((∀ x, sourceKernelPeriod R x = 1) → ∀ x, sourceKernelPeriod P x = 1) ∧
    (∀ x y, x ≠ y → (0 < P x y ↔ 0 < R x y)) ∧
    (∀ x, R x x ≤ P x x) := by
  have hr (x : E) : ∑' y, R x y = 1 := (hrow x).tsum_eq
  have hp (x : E) := mhHastingsEntry_stochastic_row μ R hμ hR hr x
  have hdb := metropolis_hastings_detailed_balance μ R hμ hR hr hsupp
  refine ⟨fun x => ⟨(hp x).2.2 ▸ (hp x).2.1.hasSum, (hp x).1⟩,
    hdb, ?_, hμlaw, ?_, ?_, ?_, metropolis_diagonal_ge_proposal μ R hμ hR hr⟩
  · funext y
    unfold sourceKernelLawAction
    simp_rw [fun x => hdb x y]
    rw [tsum_mul_left, (hp y).2.2, mul_one]
  · intro hirr x y
    obtain ⟨n, hn, hxy⟩ := hirr x y
    exact ⟨n, hn, metropolis_source_power_positive_of_proposal μ R hμ hR hr hsupp n x y hxy⟩
  · exact metropolis_source_aperiodic_of_proposal μ R hμ hR hr hsupp
  · exact fun x y hxy => metropolis_off_diagonal_support_iff μ R hμ hR hsupp x y hxy

end ProSto.Markov
