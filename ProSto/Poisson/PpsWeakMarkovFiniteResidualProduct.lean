import ProSto.Poisson.PpsWeakMarkovResidualWaitingTime
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Finite future waits after the source's survival conditioning

Source: `ch-poisson.tex`, proof of `pps-markov-faible`, lines 554–561. Once
the first `m` waits are fixed, the event `N_s=m` conditions the next wait on
surviving past `r=s-T_m`. The next wait has the exponential law conditioned on
`(r,∞)`; later waits retain their exponential laws by independence. This file
formalizes that finite product-measure step. The scalar shift of the first
residual wait is proved separately in `PpsWeakMarkovResidualWaitingTime`. It
does not yet identify the fixed-prefix conditional product with a
regular conditional law of the full process; that disintegration is the
remaining source-level gap for independence from the natural filtration.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Coordinate laws of the first `n+1` waits after conditioning the first
future wait to exceed `r`. -/
noncomputable def ppsSurvivalConditionedWaitLaws
    (rate r : ℝ) (n : ℕ) : Fin (n + 1) → Measure ℝ := fun i =>
  if i = 0 then ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r)
  else ProbabilityTheory.expMeasure rate

/-- Finite product law of those survival-conditioned waits. -/
noncomputable def ppsSurvivalConditionedWaitProduct
    (rate r : ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (ppsSurvivalConditionedWaitLaws rate r n)

/-- Conditioning a finite iid exponential product on survival of its first
coordinate only conditions that coordinate; all later coordinates retain
their exponential laws. This is the fixed-history factorization used in the
text, with the elapsed time `r` fixed by the first `m` waits. -/
theorem cond_expProduct_eq_survivalConditionedProduct
    (rate r : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi r} = ppsSurvivalConditionedWaitProduct rate r n := by
  classical
  let μ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let A : Set (Fin (n + 1) → ℝ) := {x | x 0 ∈ Ioi r}
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hpos : ProbabilityTheory.expMeasure rate (Ioi r) ≠ 0 := by
    rw [ProSto.Poisson.ExponentialMeasureMemoryless.expMeasure_tail_formula
      rate hrate r hr]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hA : μ A = ProbabilityTheory.expMeasure rate (Ioi r) := by
    have hrect : A = Set.univ.pi (fun i : Fin (n + 1) => if i = 0 then Ioi r else Set.univ) := by
      ext x
      simp [A]
    rw [hrect, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin (n + 1) => ProbabilityTheory.expMeasure rate
        (if i = 0 then Ioi r else Set.univ)) (Finset.mem_univ 0)]
    have htail : ∏ i ∈ (Finset.univ.erase (0 : Fin (n + 1))),
        ProbabilityTheory.expMeasure rate (if i = 0 then Ioi r else Set.univ) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [hi0]
    simp [htail]
  have hcondProb : IsProbabilityMeasure
      (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  letI : IsProbabilityMeasure
      (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r)) := hcondProb
  have hSigma : ∀ i : Fin (n + 1), SigmaFinite (ppsSurvivalConditionedWaitLaws rate r n i) := by
    intro i
    dsimp [ppsSurvivalConditionedWaitLaws]
    split_ifs
    · infer_instance
    · infer_instance
  letI : ∀ i : Fin (n + 1), SigmaFinite (ppsSurvivalConditionedWaitLaws rate r n i) := hSigma
  have hpi : Measure.pi (ppsSurvivalConditionedWaitLaws rate r n) =
      ProbabilityTheory.cond μ A := by
    apply Measure.pi_eq
    intro S hS
    have hrectMeas : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
    have hinter : A ∩ Set.univ.pi S = Set.univ.pi
        (fun i : Fin (n + 1) => if i = 0 then Ioi r ∩ S i else S i) := by
      ext x
      constructor
      · rintro ⟨hx, hs⟩ i hmem
        by_cases hzero : i = 0
        · subst i
          exact ⟨hx, hs 0 (by simp)⟩
        · simpa [hzero] using hs i hmem
      · intro hx
        refine ⟨?_, ?_⟩
        · change x 0 ∈ Ioi r
          exact (hx 0 (by simp)).1
        · intro i hmem
          by_cases hzero : i = 0
          · subst i
            exact (hx 0 (by simp)).2
          · simpa [hzero] using hx i hmem
    have hNum : μ (A ∩ Set.univ.pi S) =
        ProbabilityTheory.expMeasure rate (Ioi r ∩ S 0) *
          ∏ i ∈ (Finset.univ.erase (0 : Fin (n + 1))),
            ProbabilityTheory.expMeasure rate (S i) := by
      rw [hinter, Measure.pi_pi,
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin (n + 1) => ProbabilityTheory.expMeasure rate
            (if i = 0 then Ioi r ∩ S i else S i)) (Finset.mem_univ 0)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [hi0]
    have hcondCoord :
        ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r) (S 0) =
          (ProbabilityTheory.expMeasure rate (Ioi r))⁻¹ *
            ProbabilityTheory.expMeasure rate (Ioi r ∩ S 0) :=
      ProbabilityTheory.cond_apply' (hS 0) _
    have hRight : ∏ i : Fin (n + 1),
        ppsSurvivalConditionedWaitLaws rate r n i (S i) =
        (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r) (S 0)) *
          ∏ i ∈ (Finset.univ.erase (0 : Fin (n + 1))),
            ProbabilityTheory.expMeasure rate (S i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin (n + 1) => ppsSurvivalConditionedWaitLaws rate r n i (S i))
        (Finset.mem_univ 0)]
      calc
        _ = (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r) (S 0)) *
            ∏ i ∈ (Finset.univ.erase (0 : Fin (n + 1))),
              ppsSurvivalConditionedWaitLaws rate r n i (S i) := by
                simp [ppsSurvivalConditionedWaitLaws]
        _ = (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi r) (S 0)) *
            ∏ i ∈ (Finset.univ.erase (0 : Fin (n + 1))),
              ProbabilityTheory.expMeasure rate (S i) := by
                congr 1
                apply Finset.prod_congr rfl
                intro i hi
                have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                simp [ppsSurvivalConditionedWaitLaws, hi0]
    rw [ProbabilityTheory.cond_apply' hrectMeas μ, hNum, hA, hRight]
    rw [hcondCoord]
    simp [mul_assoc, mul_left_comm, mul_comm, hpos]
  exact hpi.symm

end ProSto.Poisson
