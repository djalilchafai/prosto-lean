import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.SourceMarkovProcessCharacterization
import ProSto.Markov.FiniteSetTraceStoppedHistory

/-!
# Witnesses for the two "pas forcément" clauses of the remark (lines 131–137)

Source: `ch-poisson.tex`, remark "Processus de Markov : indépendance et amnésie".
Repair companion of `ProSto.Poisson.SourceMarkovMemorylessRemark` (unchanged).
The chain on `E = ℤ` with `P(0,1) = 1`, `P(1,0) = P(1,1) = 1/2` (other states absorbing,
never visited) started at `X_0 = 0`:
1. is **not** a sum of independent increments: for every realization `X` of this
   `CM(ℤ, P, δ_0)`, the increments `X_2 - X_1` and `X_3 - X_2` are not independent;
2. visits (with probability one) the two states `0` and `1`, whose geometric holding-time
   parameters `1 - P(0,0) = 1` and `1 - P(1,1) = 1/2` differ.
A realization exists (canonical path space), so the statements are not vacuous.
-/

open MeasureTheory ProbabilityTheory ProSto.Markov
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

/-- The witness kernel on `ℤ`. -/
def sourceRemarkWitnessKernel (x y : ℤ) : ℝ≥0∞ :=
  if x = 0 then (if y = 1 then 1 else 0)
  else if x = 1 then (if y = 0 ∨ y = 1 then 2⁻¹ else 0)
  else (if y = x then 1 else 0)

theorem sourceRemarkWitnessKernel_row (x : ℤ) : ∑' y, sourceRemarkWitnessKernel x y = 1 := by
  unfold sourceRemarkWitnessKernel
  by_cases h0 : x = 0
  · simp [h0]
  · by_cases h1 : x = 1
    · simp only [h1, ite_true]
      simp only [one_ne_zero, ite_false]
      rw [tsum_eq_sum (s := {0, 1})]
      · rw [Finset.sum_pair (by norm_num)]
        simp [ENNReal.inv_two_add_inv_two]
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp [hy.1, hy.2]
    · simp [h0, h1]

/-- The witness initial law `δ_0`. -/
def sourceRemarkWitnessInit (z : ℤ) : ℝ≥0∞ := if z = 0 then 1 else 0

/-- Non-vacuity: the canonical realization of `CM(ℤ, P, δ_0)` for the witness kernel. -/
theorem sourceRemarkWitness_exists :
    ∃ S : SourceMarkovProcess (ℕ → ℤ) ℤ,
      S.transition = sourceRemarkWitnessKernel ∧ S.initialLaw = sourceRemarkWitnessInit :=
  ⟨finiteSetCanonicalSourceProcess sourceRemarkWitnessKernel sourceRemarkWitnessKernel_row 0,
    rfl, by
      funext z
      simp [finiteSetCanonicalSourceProcess, canonicalSourceLawFrom, canonicalSourceLaw,
        sourceRemarkWitnessInit]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem witness_word3 (S : SourceMarkovProcess Ω ℤ)
    (hK : S.transition = sourceRemarkWitnessKernel) (hν : S.initialLaw = sourceRemarkWitnessInit) :
    S.measure {ω | ∀ i : Fin 3, S.trajectory ω i.val = ![0, 1, 0] i} = 2⁻¹ := by
  rw [sourceMarkovProcess_prefix_probability, hK, hν]
  simp [Fin.prod_univ_succ, sourceRemarkWitnessKernel, sourceRemarkWitnessInit]

private theorem witness_word4 (S : SourceMarkovProcess Ω ℤ)
    (hK : S.transition = sourceRemarkWitnessKernel) (hν : S.initialLaw = sourceRemarkWitnessInit) :
    S.measure {ω | ∀ i : Fin 4, S.trajectory ω i.val = ![0, 1, 1, 0] i} = 2⁻¹ * 2⁻¹ := by
  rw [sourceMarkovProcess_prefix_probability, hK, hν]
  simp [Fin.prod_univ_succ, sourceRemarkWitnessKernel, sourceRemarkWitnessInit]

/-- Witness (1), "pas forcément somme d'accroissements indépendants": for every realization of
the witness chain, `X_2 - X_1` and `X_3 - X_2` are not independent. -/
theorem source_markov_remark_not_independent_increments (S : SourceMarkovProcess Ω ℤ)
    (hK : S.transition = sourceRemarkWitnessKernel) (hν : S.initialLaw = sourceRemarkWitnessInit) :
    ¬ IndepFun (fun ω => S.trajectory ω 2 - S.trajectory ω 1)
      (fun ω => S.trajectory ω 3 - S.trajectory ω 2) S.measure := by
  intro hind
  have hmeas : ∀ n, Measurable fun ω => S.trajectory ω n := fun n =>
    (measurable_pi_apply n).comp S.measurable_trajectory
  have hD1 : Measurable fun ω => S.trajectory ω 2 - S.trajectory ω 1 :=
    measurable_of_countable (fun p : ℤ × ℤ => p.1 - p.2) |>.comp ((hmeas 2).prodMk (hmeas 1))
  have hD2 : Measurable fun ω => S.trajectory ω 3 - S.trajectory ω 2 :=
    measurable_of_countable (fun p : ℤ × ℤ => p.1 - p.2) |>.comp ((hmeas 3).prodMk (hmeas 2))
  have hprod := hind.measure_inter_preimage_eq_mul {(-1 : ℤ)} {(-1 : ℤ)}
    (measurableSet_singleton _) (measurableSet_singleton _)
  -- the joint event is null: a step `1 → 0` cannot be followed by a step down from `0`
  have hjoint : S.measure ((fun ω => S.trajectory ω 2 - S.trajectory ω 1) ⁻¹' {-1} ∩
      (fun ω => S.trajectory ω 3 - S.trajectory ω 2) ⁻¹' {-1}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω
    rintro ⟨h1, h2⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    have e1 := hω 1
    have e2 := hω 2
    rw [hK] at e1 e2
    have hx2 : S.trajectory ω 2 = S.trajectory ω 1 - 1 := by omega
    have hx3 : S.trajectory ω 3 = S.trajectory ω 2 - 1 := by omega
    rw [show (1 : ℕ) + 1 = 2 from rfl, hx2] at e1
    rw [show (2 : ℕ) + 1 = 3 from rfl, hx3] at e2
    unfold sourceRemarkWitnessKernel at e1 e2
    set a := S.trajectory ω 1
    have ha : a = 1 := by
      by_contra ha
      by_cases h0 : a = 0
      · simp [h0] at e1
      · simp [h0, ha] at e1
    rw [hx2, ha] at e2
    simp at e2
  have hA : 2⁻¹ ≤ S.measure ((fun ω => S.trajectory ω 2 - S.trajectory ω 1) ⁻¹' {-1}) := by
    rw [← witness_word3 S hK hν]
    apply measure_mono
    intro ω hω
    have h1 := hω 1; have h2 := hω 2
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    simp at h1 h2
    rw [h1, h2]; norm_num
  have hB : 2⁻¹ * 2⁻¹ ≤ S.measure ((fun ω => S.trajectory ω 3 - S.trajectory ω 2) ⁻¹' {-1}) := by
    rw [← witness_word4 S hK hν]
    apply measure_mono
    intro ω hω
    have h2 := hω 2; have h3 := hω 3
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    simp at h2 h3
    rw [h2, h3]; norm_num
  rw [hjoint] at hprod
  have hpos : (0 : ℝ≥0∞) < 2⁻¹ * (2⁻¹ * 2⁻¹) := by simp
  have : 2⁻¹ * (2⁻¹ * 2⁻¹) ≤ (0 : ℝ≥0∞) := by
    rw [hprod]; exact mul_le_mul' hA hB
  exact absurd this (not_le.2 hpos)

/-- Witness (2), "plus forcément de même paramètre": the witness chain is at `0` at time `0`
and at `1` at time `1` almost surely, and the geometric holding-time parameters
`1 - P(0,0) = 1` and `1 - P(1,1) = 1/2` of these two visited states differ. -/
theorem source_markov_remark_holding_parameters_differ (S : SourceMarkovProcess Ω ℤ)
    (hK : S.transition = sourceRemarkWitnessKernel) (hν : S.initialLaw = sourceRemarkWitnessInit) :
    S.measure {ω | S.trajectory ω 0 = 0 ∧ S.trajectory ω 1 = 1} = 1 ∧
    1 - S.transition 0 0 = 1 ∧ 1 - S.transition 1 1 = 2⁻¹ ∧
    1 - S.transition 0 0 ≠ 1 - S.transition 1 1 := by
  have h01 : 1 - S.transition 0 0 = 1 := by rw [hK]; simp [sourceRemarkWitnessKernel]
  have h11 : 1 - S.transition 1 1 = 2⁻¹ := by
    rw [hK]; simp [sourceRemarkWitnessKernel, ENNReal.one_sub_inv_two]
  refine ⟨?_, h01, h11, by
    rw [h01, h11]; intro h
    have := congrArg ENNReal.toReal h
    norm_num at this⟩
  have := sourceMarkovProcess_prefix_probability S 1 ![0, 1]
  rw [hK, hν] at this
  simp [sourceRemarkWitnessKernel, sourceRemarkWitnessInit] at this
  convert this using 2

end ProSto.Poisson
