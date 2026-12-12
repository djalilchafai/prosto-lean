import ProSto.Markov.SourceScatteredExamplesK2

/-! Repair of `markov-scattered-examples-k2` (review 2026-11-21).

* `markov:L0362-L0364:0f3c44df0f`: the literal "les trajectoires ne sont
  ni déterministes" is false for some chains (identity kernel). We give a
  formal counterexample and a corrected characterization: X₁ is a.s. a function
  of X₀ iff every row P(x,·) with ν(x) > 0 is a Dirac mass. "ni linéaires" is
  qualitative (E carries no linear structure).
* `markov:L3193-L3194:0a11d8f415`: the literal Metropolis–Hastings sentence
  is false without irreducibility/aperiodicity of the proposal R: on Fin 2,
  with μ uniform and R the swap, the MH kernel is the swap, of period 2.
  The corrected companion is `source_metropolis_explicit_ergodic_reversible_chain`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

section Deterministic
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Corrected statement for line 362: for an arbitrary chain, X₁ is almost
surely a deterministic function of X₀ if and only if every transition row
from a state charged by the initial law is a Dirac mass. -/
theorem source_trajectory_deterministic_iff_dirac_rows (S : SourceMarkovProcess Ω E) :
    (∃ g : E → E, ∀ᵐ ω ∂S.measure, S.trajectory ω 1 = g (S.trajectory ω 0)) ↔
      ∀ x, S.initialLaw x ≠ 0 → ∃ z, ∀ y, S.transition x y = if y = z then 1 else 0 := by
  have := S.probability
  have hjoint (x y : E) : S.measure {ω | S.trajectory ω 0 = x ∧ S.trajectory ω 1 = y} =
      S.transition x y * S.initialLaw x := by
    rw [← S.initial_atom x]; exact sourceMarkovProcess_adjacent_joint S 0 x y
  have hm0 (x : E) : MeasurableSet {ω | S.trajectory ω 0 = x} :=
    (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)
  have hm1 (y : E) : MeasurableSet {ω | S.trajectory ω 1 = y} :=
    (measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S 1)
  have hfin (x : E) : S.initialLaw x ≠ ⊤ := by rw [← S.initial_atom x]; exact measure_ne_top _ _
  constructor
  · rintro ⟨g, hg⟩ x hx
    refine ⟨g x, fun y => ?_⟩
    have hae : {ω | S.trajectory ω 0 = x ∧ S.trajectory ω 1 = y} =ᵐ[S.measure]
        {ω | S.trajectory ω 0 = x ∧ g x = y} := by
      apply Filter.Eventually.set_eq
      filter_upwards [hg] with ω hω
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, by rw [← h0, ← hω, h1]⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, by rw [hω, h0, h1]⟩
    have h := hjoint x y
    rw [measure_congr hae] at h
    split_ifs with hy
    · subst hy
      simp only [and_true] at h
      rw [S.initial_atom x] at h
      have h' : 1 * S.initialLaw x = S.transition x (g x) * S.initialLaw x := by rw [one_mul]; exact h
      exact ((ENNReal.mul_left_inj hx (hfin x)).mp h').symm
    · have he : {ω | S.trajectory ω 0 = x ∧ g x = y} = ∅ := by
        ext ω; simp [Ne.symm hy]
      rw [he, measure_empty] at h
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hx
  · intro h
    classical
    let g : E → E := fun x => if hx : S.initialLaw x ≠ 0 then (h x hx).choose else x
    refine ⟨g, ?_⟩
    rw [ae_iff]
    have hsub : {ω | ¬ S.trajectory ω 1 = g (S.trajectory ω 0)} ⊆
        ⋃ x, ({ω | S.trajectory ω 0 = x} \ {ω | S.trajectory ω 0 = x ∧ S.trajectory ω 1 = g x}) := by
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨S.trajectory ω 0, rfl, fun h' => hω h'.2⟩
    apply measure_mono_null hsub (measure_iUnion_null fun x => ?_)
    have hsubset : {ω | S.trajectory ω 0 = x ∧ S.trajectory ω 1 = g x} ⊆ {ω | S.trajectory ω 0 = x} :=
      fun ω h => h.1
    rw [measure_sdiff hsubset ((hm0 x).inter (hm1 _)).nullMeasurableSet (measure_ne_top _ _),
      hjoint, S.initial_atom]
    by_cases hx : S.initialLaw x = 0
    · simp [hx]
    · have hz := (h x hx).choose_spec (g x)
      have hgx : g x = (h x hx).choose := dite_eq_left hx
      rw [hgx, ite_eq_left rfl] at hz
      rw [hgx, hz, one_mul, tsub_self]

/-- The identity kernel on two states. -/
def identityTwoStateKernel (x y : Fin 2) : ℝ≥0∞ := if x = y then 1 else 0

theorem identityTwoStateKernel_row_sum (x : Fin 2) : ∑' y, identityTwoStateKernel x y = 1 := by
  rw [tsum_fintype]; fin_cases x <;> simp [identityTwoStateKernel]

/-- Counterexample to the literal line 362 ("trajectories are not
deterministic"): chains with the identity kernel exist, and for each of them
X₁ is almost surely a deterministic function of X₀ (indeed X₁ = X₀). -/
theorem trajectories_not_deterministic_literal_counterexample :
    (∃ S : SourceMarkovProcess (ℕ → Fin 2) (Fin 2), S.transition = identityTwoStateKernel) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω (Fin 2)),
      S.transition = identityTwoStateKernel →
      ∃ g : Fin 2 → Fin 2, ∀ᵐ ω ∂S.measure, S.trajectory ω 1 = g (S.trajectory ω 0) := by
  refine ⟨⟨finiteSetCanonicalSourceProcess identityTwoStateKernel identityTwoStateKernel_row_sum 0, rfl⟩,
    fun S hS => (source_trajectory_deterministic_iff_dirac_rows S).mpr fun x _ => ⟨x, fun y => ?_⟩⟩
  rw [hS]; simp [identityTwoStateKernel, eq_comm]

end Deterministic

/-! ### Metropolis–Hastings counterexample, line 3193 -/

/-- The swap proposal on two states. -/
def swapProposal (x y : Fin 2) : ℝ := if x = y then 0 else 1

/-- The uniform target on two states. -/
def uniformTwoTarget (_x : Fin 2) : ℝ := 1 / 2

theorem mh_swap_eq_swap : mhHastingsEntry uniformTwoTarget swapProposal = swapProposal := by
  funext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [mhHastingsEntry, mhOffDiagonalEntry, mhAcceptance, swapProposal, uniformTwoTarget,
      tsum_fintype, Fin.sum_univ_two]

theorem swap_power (n : ℕ) (x y : Fin 2) :
    realKernelPower swapProposal n x y = if (Even n ↔ x = y) then 1 else 0 := by
  induction n generalizing y with
  | zero => by_cases h : x = y <;> simp [realKernelPower, h]
  | succ n ih =>
    change (∑' z, realKernelPower swapProposal n x z * swapProposal z y) = _
    rw [tsum_fintype, Fin.sum_univ_two, ih, ih]
    fin_cases x <;> fin_cases y <;> by_cases he : Even n <;>
      simp [swapProposal, he, Nat.even_add_one]

/-- Counterexample to the literal lines 3193–3194: with μ uniform on two
states (charging every state) and the swap proposal (stochastic, symmetric
support, irreducible but periodic), the Metropolis–Hastings kernel is the
swap itself, which is not aperiodic (its period at 0 is not 1). Hence the
corrected statement `source_metropolis_explicit_ergodic_reversible_chain`
needs R aperiodic (and irreducible). -/
theorem metropolis_aperiodic_literal_counterexample :
    (∀ x, 0 < uniformTwoTarget x) ∧ HasSum uniformTwoTarget 1 ∧
    (∀ x y, 0 ≤ swapProposal x y) ∧ (∀ x, ∑' y, swapProposal x y = 1) ∧
    (∀ x y, swapProposal x y = 0 ↔ swapProposal y x = 0) ∧
    RealKernelIrreducible (mhHastingsEntry uniformTwoTarget swapProposal) ∧
    sourceKernelPeriod (mhHastingsEntry uniformTwoTarget swapProposal) 0 ≠ 1 := by
  rw [mh_swap_eq_swap]
  refine ⟨fun _ => by norm_num [uniformTwoTarget], ?_, fun x y => by unfold swapProposal; split_ifs <;> norm_num,
    fun x => ?_, fun x y => ?_, fun x y => ?_, ?_⟩
  · have := hasSum_fintype uniformTwoTarget
    rwa [Fin.sum_univ_two, show uniformTwoTarget 0 + uniformTwoTarget 1 = 1 by
      norm_num [uniformTwoTarget]] at this
  · rw [tsum_fintype]; fin_cases x <;> simp [swapProposal, Fin.sum_univ_two]
  · unfold swapProposal; by_cases h : x = y <;> simp [h, Ne.symm]
  · by_cases h : x = y
    · exact ⟨2, by norm_num, by rw [swap_power]; simp [h]⟩
    · exact ⟨1, le_rfl, by rw [swap_power]; simp [h]⟩
  · intro h1
    have hne : (PositiveRealReturnTime swapProposal 0).Nonempty :=
      ⟨2, by norm_num, by rw [swap_power]; simp⟩
    have h2 : 2 ∣ sourceKernelPeriod swapProposal 0 := by
      apply (sourceKernelPeriod_gcd_of_nonempty swapProposal 0 hne 2).mp
      intro n hn
      have hp := hn.2
      rw [swap_power] at hp
      by_contra hodd
      have : ¬ Even n := fun he => hodd (even_iff_two_dvd.mp he)
      simp [this] at hp
    rw [h1] at h2
    norm_num at h2

end ProSto.Markov
