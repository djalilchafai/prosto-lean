import ProSto.Poisson.SourcePoissonWeakRestrictedShift
import ProSto.Poisson.SourcePoissonCountAtDiscreteStopping
import Mathlib.Algebra.BigOperators.Fin

/-! Source `pps-carac` (i) ⇒ (ii): successive weak-Markov factorizations
prove the joint atoms of all increments. No increment-independence family
or finite-block law is assumed. Nondecreasing grids include repeated times. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_counting_increment_atoms_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (time : Fin (n+1) → ℝ≥0) (htime : Monotone time) (counts : Fin n → ℕ) :
    P {ω | ∀ i : Fin n, sourcePoissonIidPath E ω (time i.succ) -
      sourcePoissonIidPath E ω (time i.castSucc) = counts i} =
      ∏ i : Fin n, P {ω | sourcePoissonIidPath E ω (time i.succ) -
        sourcePoissonIidPath E ω (time i.castSucc) = counts i} := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let X : Fin (n+1) → Ω → ℕ := fun i ω => sourcePoissonIidPath E ω (time i.succ) -
      sourcePoissonIidPath E ω (time i.castSucc)
    let A := {ω | ∀ i : Fin n, X i.castSucc ω = counts i.castSucc}
    let s := time (Fin.last n).castSucc
    let u := time (Fin.last (n+1))
    let d : ℝ≥0 := u-s
    have hsu : s ≤ u := htime (Fin.le_last _)
    have hsplus : s+d = u := add_tsub_cancel_of_le hsu
    have hAt : MeasurableSet[sourcePoissonIidPastSigma E s] A := by
      change MeasurableSet[sourcePoissonIidPastSigma E s] {ω | ∀ i : Fin n, X i.castSucc ω = counts i.castSucc}
      simp only [← Set.iInter_ofPred]
      apply MeasurableSet.iInter
      intro i
      have hright : time i.castSucc.succ ≤ s := htime (by change i.val+1 ≤ n; omega)
      have hleft : time i.castSucc.castSucc ≤ s := htime (by change i.val ≤ n; omega)
      have hmright := (sourcePoissonIidPath_measurable_naturalPast E (time i.castSucc.succ)).mono
        (sourcePoissonIidPastSigma_mono E hright) le_rfl
      have hmleft := (sourcePoissonIidPath_measurable_naturalPast E (time i.castSucc.castSucc)).mono
        (sourcePoissonIidPastSigma_mono E hleft) le_rfl
      exact measurableSet_eq_fun (hmright.sub hmleft) measurable_const
    let D : Set (ℝ≥0 → ℕ) := {p | p d = counts (Fin.last n)}
    have hD : MeasurableSet D := (measurableSet_singleton _).preimage (measurable_pi_apply d)
    have hf : Measurable (sourcePoissonIidShift E s) :=
      (measurable_sourcePoissonShiftedPath s).comp (Measurable.of_eval hE)
    have heLast : sourcePoissonIidShift E s ⁻¹' D = {ω | X (Fin.last n) ω = counts (Fin.last n)} := by
      ext ω
      change sourcePoissonIidShift E s ω d = counts (Fin.last n) ↔ _
      simp only [sourcePoissonIidShift, sourcePoissonShiftedPath, X, sourcePoissonIidPath,
        sourcePoissonPath, ← NNReal.coe_add, hsplus]
      rfl
    have hmass : sourcePoissonProcessLaw rate D = P {ω | X (Fin.last n) ω = counts (Fin.last n)} := by
      rw [← (sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s).map_eq,
        Measure.map_apply hf hD, heLast]
    have hfactor : P ({ω | X (Fin.last n) ω = counts (Fin.last n)} ∩ A) =
        P A * P {ω | X (Fin.last n) ω = counts (Fin.last n)} := by
      have h := congrArg (fun μ : Measure (ℝ≥0 → ℕ) => μ D)
        (sourcePoisson_weak_restricted_shift P E hE rate hr hlaw hind s A hAt)
      rw [Measure.map_apply hf hD, Measure.restrict_apply (hD.preimage hf),
        Measure.smul_apply, heLast, hmass] at h
      exact h
    have hwhole : {ω | ∀ i : Fin (n+1), X i ω = counts i} =
        {ω | X (Fin.last n) ω = counts (Fin.last n)} ∩ A := by
      ext ω
      exact Fin.forall_iff_castSucc
    have hprefix : P A = ∏ i : Fin n, P {ω | X i.castSucc ω = counts i.castSucc} := by
      have hm : Monotone (fun i : Fin (n+1) => time i.castSucc) :=
        fun i j hij => htime (Fin.castSucc_le_castSucc_iff.mpr hij)
      exact ih (fun i : Fin (n+1) => time i.castSucc) hm (fun i => counts i.castSucc)
    change P {ω | ∀ i : Fin (n+1), X i ω = counts i} = _
    rw [hwhole, hfactor, hprefix, Fin.prod_univ_castSucc]

end ProSto.Poisson
