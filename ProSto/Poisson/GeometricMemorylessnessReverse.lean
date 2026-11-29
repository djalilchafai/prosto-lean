import Mathlib

/-!
# The reverse implication in the geometric memorylessness lemma

Source: `ch-poisson.tex`, Lemma `geomem`, proof lines 84–86. The proof computes
`P(X - n > m | X > n)` as the ratio of two tails and obtains `q^m`, where
`q = 1 - p`. We encode the waiting-time law on `ℕ` with zero mass at zero and
use its shift by one as Mathlib's geometric measure on failure counts.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson.GeometricMemorylessnessReverse

private theorem geometric_tail_formula
    (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (n : ℕ) :
    geometricMeasure p (Ici n) = ENNReal.ofReal ((1 - p : ℝ) ^ n) := by
  let q : ℝ := 1 - p
  have q_pos : 0 < q := by
    dsimp [q]
    have hp_lt_one : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (by
      intro h
      apply hp1
      exact Subtype.ext h)
    linarith
  induction n with
  | zero =>
      have hIci_zero : (Ici 0 : Set ℕ) = Set.univ := by ext k; simp
      rw [hIci_zero, measure_univ]
      simp
  | succ n ih =>
      have disjoint_partition : Disjoint ({n} : Set ℕ) (Ici (n + 1)) := by simp
      have cover_partition : ({n} : Set ℕ) ∪ Ici (n + 1) = Ici n := by
        ext k
        simp only [mem_union, mem_singleton_iff, mem_Ici]
        omega
      have actual_partition :
          geometricMeasure p {n} + geometricMeasure p (Ici (n + 1)) =
            ENNReal.ofReal (q ^ n) := by
        calc
          geometricMeasure p {n} + geometricMeasure p (Ici (n + 1)) =
              geometricMeasure p ({n} ∪ Ici (n + 1)) := by
                symm
                exact measure_union disjoint_partition measurableSet_Ici
          _ = geometricMeasure p (Ici n) := by rw [cover_partition]
          _ = ENNReal.ofReal (q ^ n) := by simpa [q] using ih
      have target_partition :
          geometricMeasure p {n} + ENNReal.ofReal (q ^ (n + 1)) =
            ENNReal.ofReal (q ^ n) := by
        rw [geometricMeasure_singleton hp0]
        rw [show (1 - p : ℝ) = q by rfl]
        rw [← ENNReal.ofReal_add
          (mul_nonneg (pow_nonneg (le_of_lt q_pos) n) p.2.1)
          (pow_nonneg (le_of_lt q_pos) (n + 1))]
        rw [pow_succ]
        have hp_real : (p : ℝ) + q = 1 := by dsimp [q]; ring
        rw [← mul_add]
        rw [hp_real]
        simp
      have sum_equality :
          geometricMeasure p {n} + geometricMeasure p (Ici (n + 1)) =
            geometricMeasure p {n} + ENNReal.ofReal (q ^ (n + 1)) := by
        rw [actual_partition, target_partition]
      have finite_tail : geometricMeasure p (Ici (n + 1)) ≠ ⊤ :=
        measure_ne_top _ _
      have finite_singleton : geometricMeasure p {n} ≠ ⊤ := measure_ne_top _ _
      have next_tail := (ENNReal.add_right_inj finite_singleton).mp sum_equality
      simpa [q] using next_tail

/-! The proof below turns equality of shifted geometric laws into the same
geometric tail sequence for the waiting-time law. -/

theorem geometric_law_implies_memoryless
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (no_mass_at_zero : μ {0} = 0)
    (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (shifted_law_is_geometric :
      μ.map (fun x : ℕ => x - 1) = geometricMeasure p) :
    ∀ n : ℕ,
      (ProbabilityTheory.cond μ (Ioi n)).map (fun x : ℕ => x - n) = μ := by
  let q : ℝ := 1 - p

  have q_pos : 0 < q := by
    dsimp [q]
    have hp_lt_one : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (by
      intro h
      apply hp1
      exact Subtype.ext h)
    linarith

  let shiftedLaw : Measure ℕ := μ.map (fun x : ℕ => x - 1)

  have shifted_tail_matches_waiting_tail (k : ℕ) :
      shiftedLaw (Ici k) = μ (Ioi k) := by
    rw [show shiftedLaw = μ.map (fun x : ℕ => x - 1) by rfl,
      Measure.map_apply (by fun_prop) measurableSet_Ici]
    cases k with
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
    | succ k =>
        have shift_preimage :
            (fun x : ℕ => x - 1) ⁻¹' Ici (k + 1) = Ioi (k + 1) := by
          ext x
          simp only [mem_preimage, mem_Ici, mem_Ioi]
          omega
        rw [shift_preimage]

  have waiting_tail_formula (k : ℕ) : μ (Ioi k) = ENNReal.ofReal (q ^ k) := by
    calc
      μ (Ioi k) = shiftedLaw (Ici k) := (shifted_tail_matches_waiting_tail k).symm
      _ = geometricMeasure p (Ici k) := by
        change (μ.map (fun x : ℕ => x - 1)) (Ici k) = _
        rw [shifted_law_is_geometric]
      _ = ENNReal.ofReal (q ^ k) := by
        simpa [q] using geometric_tail_formula p hp0 hp1 k

  have waiting_tails_positive (k : ℕ) : μ (Ioi k) ≠ 0 := by
    rw [waiting_tail_formula]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos q_pos k)

  intro n
  let S : Set ℕ := Ioi n
  let conditionalLaw : Measure ℕ := ProbabilityTheory.cond μ S
  let shiftedConditionalLaw : Measure ℕ := conditionalLaw.map (fun x : ℕ => x - n)

  have conditionalLaw_univ : conditionalLaw Set.univ = 1 := by
    change ProbabilityTheory.cond μ S Set.univ = 1
    rw [ProbabilityTheory.cond_apply' MeasurableSet.univ μ]
    rw [Set.inter_univ]
    exact ENNReal.inv_mul_cancel (waiting_tails_positive n) (measure_ne_top μ S)

  have shiftedConditionalLaw_univ : shiftedConditionalLaw Set.univ = 1 := by
    rw [show shiftedConditionalLaw = conditionalLaw.map (fun x : ℕ => x - n) by rfl,
        Measure.map_apply (by fun_prop) MeasurableSet.univ]
    exact conditionalLaw_univ

  have shiftedConditionalLaw_finite : IsFiniteMeasure shiftedConditionalLaw := by
    refine ⟨?_⟩
    rw [shiftedConditionalLaw_univ]
    simp

  refine @Measure.ext_of_Ici ℕ _ _ _ _ _ _ shiftedConditionalLaw μ
    shiftedConditionalLaw_finite ?_
  intro m
  cases m with
  | zero =>
      rw [show shiftedConditionalLaw = conditionalLaw.map (fun x : ℕ => x - n) by rfl,
        Measure.map_apply (by fun_prop) measurableSet_Ici]
      have preimage_univ : (fun x : ℕ => x - n) ⁻¹' Ici 0 = Set.univ := by
        ext x
        simp
      rw [preimage_univ]
      rw [show conditionalLaw Set.univ = 1 by exact conditionalLaw_univ]
      simp [measure_univ]
  | succ m =>
      have preimage_conditioned_tail :
          S ∩ (fun x : ℕ => x - n) ⁻¹' Ici (m + 1) = Ioi (n + m) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Ici]
        constructor
        · rintro ⟨hn, hm⟩
          have hxn : n ≤ x := Nat.le_of_lt hn
          have hsub : x - n + n = x := Nat.sub_add_cancel hxn
          omega
        · intro hx
          have hxn : n ≤ x := Nat.le_of_lt (by omega)
          have h_add : (m + 1) + n ≤ x := by omega
          have hm_sub : m + 1 ≤ x - n := (Nat.le_sub_iff_add_le hxn).2 h_add
          exact ⟨lt_of_le_of_lt (Nat.le_add_right n m) hx, hm_sub⟩

      have conditional_shifted_tail :
          shiftedConditionalLaw (Ici (m + 1)) = μ (Ioi (n + m)) / μ (Ioi n) := by
        change (conditionalLaw.map (fun x : ℕ => x - n)) (Ici (m + 1)) = _
        rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
        change ProbabilityTheory.cond μ S ((fun x : ℕ => x - n) ⁻¹' Ici (m + 1)) = _
        have measurable_preimage :
            MeasurableSet ((fun x : ℕ => x - n) ⁻¹' Ici (m + 1)) :=
          measurableSet_Ici.preimage (by fun_prop)
        rw [ProbabilityTheory.cond_apply' (s := S)
          (t := (fun x : ℕ => x - n) ⁻¹' Ici (m + 1)) measurable_preimage μ]
        rw [preimage_conditioned_tail]
        simp [S, div_eq_mul_inv, mul_comm]

      have quotient_of_geometric_tails :
          μ (Ioi (n + m)) / μ (Ioi n) = ENNReal.ofReal (q ^ m) := by
        rw [waiting_tail_formula (n + m), waiting_tail_formula n]
        rw [Nat.add_comm n m, pow_add]
        rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt q_pos) m)]
        have hden_nonzero : ENNReal.ofReal (q ^ n) ≠ 0 :=
          ENNReal.ofReal_ne_zero_iff.mpr (pow_pos q_pos n)
        have hden_ne_top : ENNReal.ofReal (q ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [div_eq_mul_inv]
        calc
          ENNReal.ofReal (q ^ m) * ENNReal.ofReal (q ^ n) *
              (ENNReal.ofReal (q ^ n))⁻¹ =
            ENNReal.ofReal (q ^ m) *
              (ENNReal.ofReal (q ^ n) * (ENNReal.ofReal (q ^ n))⁻¹) := by ac_rfl
          _ = ENNReal.ofReal (q ^ m) := by
            rw [ENNReal.mul_inv_cancel hden_nonzero hden_ne_top, mul_one]

      have source_tail : μ (Ici (m + 1)) = ENNReal.ofReal (q ^ m) := by
        have hIci_eq_Ioi : Ici (m + 1) = Ioi m := by
          ext k
          simp only [mem_Ici, mem_Ioi]
          omega
        rw [hIci_eq_Ioi, waiting_tail_formula]

      rw [conditional_shifted_tail, quotient_of_geometric_tails, source_tail]

end ProSto.Poisson.GeometricMemorylessnessReverse
