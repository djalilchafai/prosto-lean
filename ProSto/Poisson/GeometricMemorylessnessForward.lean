import Mathlib
import ProSto.Poisson.ConditionalLawToTail
import ProSto.Poisson.MemorylessnessToTail
import ProSto.Poisson.GeometricMemorylessness
import ProSto.Poisson.GeometricTailLaw

/-!
# The forward implication in the geometric memorylessness lemma

Source: `ch-poisson.tex`, Lemma `geomem`, proof lines 70–83.

We encode the law of an `ℕ*`-valued waiting time `X` as its law `μ` on `ℕ`
with no mass at zero. The map `x ↦ x - 1` sends `μ` to the law of `X - 1`,
the number of failures before the first success, which is Mathlib's
`ℕ`-valued convention. Thus the theorem concludes the shifted version of the
source's `Geo_{ℕ*}` law.

The proof composes the source's stated steps: conditional-law equality gives a
tail quotient, cancellation gives multiplicativity, induction gives the power
tail, and the singleton-plus-tail argument identifies the shifted law. The
source treats this as one chain of implications.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson.GeometricMemorylessnessForward

/-- The law shifted from waiting times `ℕ*` to failure counts `ℕ` is geometric
when the original law has the memoryless property in the source.

The condition `μ {0} = 0` encodes the source's support `ℕ*`; positive tails
make every conditional law in the source well-defined. -/
theorem shifted_law_is_geometric_of_memoryless
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (no_mass_at_zero : μ {0} = 0)
    (positive_tails : ∀ n : ℕ, μ (Ioi n) ≠ 0)
    (memoryless_law :
      ∀ n : ℕ,
        (ProbabilityTheory.cond μ (Ioi n)).map (fun x : ℕ => x - n) = μ) :
    ∃ p : unitInterval,
      (p : ℝ) = 1 - (μ (Ioi 1)).toReal ∧
        μ.map (fun x : ℕ => x - 1) = geometricMeasure p := by
  let shiftedLaw : Measure ℕ := μ.map fun x : ℕ => x - 1

  have shiftedLaw_probability : IsProbabilityMeasure shiftedLaw := by
    refine ⟨?_⟩
    rw [show shiftedLaw = μ.map (fun x : ℕ => x - 1) by rfl,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp

  have shifted_tail_matches_waiting_tail (n : ℕ) :
      shiftedLaw (Ici n) = μ (Ioi n) := by
    rw [show shiftedLaw = μ.map (fun x : ℕ => x - 1) by rfl,
      Measure.map_apply (by fun_prop) measurableSet_Ici]
    cases n with
    | zero =>
        have waiting_tail_is_one : μ (Ioi 0) = 1 := by
          have disjoint_zero_tail : Disjoint (Ioi 0) ({0} : Set ℕ) := by simp
          have cover_zero_tail : Ioi 0 ∪ ({0} : Set ℕ) = Set.univ := by
            ext x
            simp
          calc
            μ (Ioi 0) = μ (Ioi 0) + μ {0} := by rw [no_mass_at_zero]; simp
            _ = μ (Ioi 0 ∪ {0}) :=
              (measure_union disjoint_zero_tail (measurableSet_singleton 0)).symm
            _ = μ Set.univ := by rw [cover_zero_tail]
            _ = 1 := measure_univ
        simp [waiting_tail_is_one]
    | succ n =>
        have shift_preimage :
            (fun x : ℕ => x - 1) ⁻¹' Ici (n + 1) = Ioi (n + 1) := by
          ext x
          simp only [mem_preimage, mem_Ici, mem_Ioi]
          omega
        rw [shift_preimage]

  have tail_quotient :=
    ConditionalLawToTail.conditional_law_identity_implies_tail_quotient
      μ no_mass_at_zero positive_tails memoryless_law

  have waiting_tail_zero : μ (Ioi 0) = 1 := by
    have disjoint_zero_tail : Disjoint (Ioi 0) ({0} : Set ℕ) := by simp
    have cover_zero_tail : Ioi 0 ∪ ({0} : Set ℕ) = Set.univ := by
      ext x
      simp
    calc
      μ (Ioi 0) = μ (Ioi 0) + μ {0} := by rw [no_mass_at_zero]; simp
      _ = μ (Ioi 0 ∪ {0}) :=
        (measure_union disjoint_zero_tail (measurableSet_singleton 0)).symm
      _ = μ Set.univ := by rw [cover_zero_tail]
      _ = 1 := measure_univ

  let realTail : ℕ → ℝ := fun n => (μ (Ioi n)).toReal

  have real_tail_positive : ∀ n : ℕ, 0 < realTail n := by
    intro n
    simp [realTail, ENNReal.toReal_pos_iff, pos_iff_ne_zero,
      positive_tails n, Ne.lt_top (measure_ne_top μ (Ioi n))]

  have real_tail_quotient (n m : ℕ) :
      realTail (n + m) / realTail n = realTail m := by
    have h := congrArg ENNReal.toReal (tail_quotient n m)
    simpa [realTail] using h

  have real_tail_product (n m : ℕ) :
      realTail (n + m) = realTail n * realTail m :=
    MemorylessnessToTail.conditional_tail_identity_gives_tail_multiplication
      realTail real_tail_positive real_tail_quotient n m

  have real_tail_zero : realTail 0 = 1 := by
    simp [realTail, waiting_tail_zero]

  have real_tail_power : ∀ n : ℕ, realTail n = realTail 1 ^ n :=
    GeometricMemorylessness.tail_is_power_of_first_tail
      realTail real_tail_zero real_tail_product

  let q : ℝ := realTail 1

  have tail_as_ofReal (n : ℕ) :
      ENNReal.ofReal (realTail n) = μ (Ioi n) := by
    dsimp [realTail]
    exact ENNReal.ofReal_toReal (measure_ne_top μ (Ioi n))

  have shifted_tail_formula (n : ℕ) :
      shiftedLaw (Ici n) = ENNReal.ofReal (q ^ n) := by
    calc
      shiftedLaw (Ici n) = μ (Ioi n) := shifted_tail_matches_waiting_tail n
      _ = ENNReal.ofReal (realTail n) := (tail_as_ofReal n).symm
      _ = ENNReal.ofReal (realTail 1 ^ n) := by rw [real_tail_power n]
      _ = ENNReal.ofReal (q ^ n) := by rw [show realTail 1 = q by rfl]

  have shifted_tails_positive : ∀ n : ℕ, shiftedLaw (Ici n) ≠ 0 := by
    intro n
    rw [shifted_tail_matches_waiting_tail]
    exact positive_tails n

  obtain ⟨p, hp, hgeometric⟩ :=
    GeometricTailLaw.probability_measure_eq_geometric_of_Ici_tails
      shiftedLaw q shifted_tail_formula shifted_tails_positive
  exact ⟨p, hp, by simpa [shiftedLaw] using hgeometric⟩

end ProSto.Poisson.GeometricMemorylessnessForward
