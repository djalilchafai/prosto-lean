import ProSto.Brownian.FilteredIncrementConditionalJointLaw
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The deterministic finite-dimensional weak Markov step for the source's
arbitrary supplied filtration. Its inputs are adaptation, each increment's
independence from the past, and its time-homogeneous law. No full-path weak
Markov law or independence is assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem filtered_stationary_increment_finite_law
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω - B s ω) = ν (t-s))
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F s] A) (hpos : P A ≠ 0)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    HasLaw (fun ω (i : Fin n) => B (s+u i.succ) ω - B (s+u i.castSucc) ω)
      (Measure.pi (fun i : Fin n => ν (u i.succ-u i.castSucc))) (ProbabilityTheory.cond P A) := by
  let m := fun i : Fin n => F (s+u i.castSucc)
  let X := fun (i : Fin n) ω => B (s+u i.succ) ω - B (s+u i.castSucc) ω
  have hX (i : Fin n) : Measurable (X i) :=
    ((hadapt _).mono (F.le _) le_rfl).sub ((hadapt _).mono (F.le _) le_rfl)
  have hi (i : Fin n) : Indep (MeasurableSpace.comap (X i) inferInstance) (m i) P :=
    hind _ _ (add_le_add (le_rfl : s ≤ s) (hu (Fin.castSucc_le_succ i)))
  have hp (i j : Fin n) (hji : j < i) : Measurable[m i] (X j) := by
    have hjsi : j.succ ≤ i.castSucc := by
      exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hji))
    have hjs := add_le_add (le_rfl : s ≤ s) (hu hjsi)
    have hjc := (add_le_add (le_rfl : s ≤ s) (hu (Fin.castSucc_le_succ j))).trans hjs
    exact ((hadapt _).mono (F.mono hjs) le_rfl).sub
      ((hadapt _).mono (F.mono hjc) le_rfl)
  have hAs (i : Fin n) : MeasurableSet[m i] A :=
    F.mono (le_add_of_nonneg_right (u i.castSucc).prop) _ hA
  have hjoint := filtered_increment_conditional_joint_law P m X (fun i => F.le _) hX hi hp
    A (F.le s _ hA) hAs hpos
  have hmarg (i : Fin n) : P.map (X i) = ν (u i.succ-u i.castSucc) := by
    have hh := hlaw (s+u i.castSucc) (s+u i.succ)
      (add_le_add (le_rfl : s ≤ s) (hu (Fin.castSucc_le_succ i)))
    simpa only [X, add_tsub_add_eq_tsub_left] using hh
  simpa only [hmarg] using hjoint

end ProSto.Brownian
