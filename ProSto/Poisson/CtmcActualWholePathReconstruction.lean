import ProSto.Poisson.CtmcMarkedPathReconstruction

/-! Simultaneous all-time reconstruction of the original process from its
actual marked jumps. The proof uses the original counting index and genuine
state-change count, including the absorbing/infinite next-clock branch. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcActualMark_time (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) :
    sourceCtmcMarkTime (C.marks ω n) = sourceCtmcActualEmbeddedTime C.chain C.waits n ω := by
  change sourceCtmcMarkTime (sourceCtmcActualMark C.chain C.waits n ω) = _
  cases hU : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n with
  | top =>
    simp [sourceCtmcActualMark,sourceCtmcMarkTime,hU,sourceCtmcActualEmbeddedTime,
      sourceCtmcEmbeddedClock,sourceCtmcClockAt]
  | coe u =>
    have hf : sourceCtmcActualEmbeddedTime C.chain C.waits n ω ≠ ∞ := by
      apply (sourceCtmcClockAt_ne_top_iff _ _).mpr
      rw [hU]
      exact WithTop.coe_ne_top
    have hn : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n ≠ ⊤ := by rw [hU]; exact WithTop.coe_ne_top
    unfold sourceCtmcActualMark
    rw [ite_eq_right hn]
    exact ENNReal.ofReal_toReal hf

theorem sourceCtmcActualMark_state (C : SourceCtmcOriginalConstruction Ω E) (d : E)
    (n u : ℕ) (ω : Ω) (hU : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n = (u : WithTop ℕ)) :
    sourceCtmcMarkState d (C.marks ω n) = C.chain.trajectory ω u := by
  have hn : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n ≠ ⊤ := by rw [hU]; exact WithTop.coe_ne_top
  change sourceCtmcMarkState d (sourceCtmcActualMark C.chain C.waits n ω) = _
  unfold sourceCtmcActualMark
  rw [ite_eq_right hn]
  change sourceCtmcEmbeddedState C.chain n ω = _
  unfold sourceCtmcEmbeddedState
  rw [hU]
  rfl

/-- Every actual original path, on the positive unbounded original-clock
set, is reconstructed at every real time from the actual marked sequence. -/
theorem sourceCtmc_actual_reconstruction_all_times (C : SourceCtmcOriginalConstruction Ω E) (d : E) (ω : Ω)
    (hp : ∀ k,0 < sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω)
    (hb : ∀ b : ℝ,∃ k,b < sourcePoissonArrival
      (fun j => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits j ω) k) :
    ∀ t : ℝ≥0,sourceCtmcReconstructPath d (C.marks ω) t = C.path ω t := by
  intro t
  let z := C.chain.trajectory ω
  let w : ℕ → ℝ := fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω
  let R := sourceCtmcChangeCount z (sourcePoissonCount w t)
  have hthreshold (n : ℕ) : sourceCtmcMarkTime (C.marks ω n) ≤ (t : ℝ≥0∞) ↔ n ≤ R := by
    rw [sourceCtmcActualMark_time]
    exact sourceCtmcEmbeddedClock_threshold z w hp hb t n
  have hafter : (t : ℝ≥0∞) < sourceCtmcMarkTime (C.marks ω (R+1)) := by
    apply lt_of_not_ge
    intro h
    have := (hthreshold (R+1)).mp h
    omega
  have hE : ∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (C.marks ω k) := ⟨R+1,hafter⟩
  have hcut : sourceCtmcMarkCut t (C.marks ω) = R+1 := by
    unfold sourceCtmcMarkCut
    apply (Nat.find_eq_iff _).mpr
    constructor
    · intro _
      exact hafter
    · intro j hj hpred
      exact (not_lt_of_ge ((hthreshold j).mpr (by omega))) (hpred hE)
  have hcur : sourceCtmcEmbeddedIndex z R ≤ (sourcePoissonCount w t : WithTop ℕ) :=
    (sourceCtmcEmbeddedIndex_le_iff z R _).mpr le_rfl
  obtain ⟨u,hU⟩ : ∃ u : ℕ,sourceCtmcEmbeddedIndex z R = (u : WithTop ℕ) := by
    cases hu : sourceCtmcEmbeddedIndex z R with
    | top => simp [hu] at hcur
    | coe u => exact ⟨u,rfl⟩
  have huN : u ≤ sourcePoissonCount w t := by rw [hU] at hcur; exact WithTop.coe_le_coe.mp hcur
  have hstart := (sourceCtmcCount_threshold w hp hb u t).mpr huN
  have hnext : (t : ℝ≥0∞) < sourceCtmcEmbeddedClock z w (R+1) := by
    rw [sourceCtmcActualMark_time] at hafter
    exact hafter
  have hstate := sourceCtmcClockPath_constant_before_next z w hp hb R u hU t hstart hnext
  unfold sourceCtmcReconstructPath
  rw [hcut,Nat.pred_succ,sourceCtmcActualMark_state C d R u ω hU]
  exact hstate.symm

/-- Equality of entire paths on one AE set, rather than a separate AE
statement for each observation time. -/
theorem sourceCtmc_actual_whole_path_reconstructed_ae (C : SourceCtmcOriginalConstruction Ω E) (d : E) :
    C.path =ᵐ[C.chain.measure] sourceCtmcReconstructPath d ∘ C.marks := by
  letI := C.chain.probability
  have hp := sourceCtmc_waits_positive_ae C.chain.measure (fun k ω => C.chain.trajectory ω k)
    C.waits C.rate C.rate_pos C.wait_law
  filter_upwards [hp,C.nonexplosion] with ω hp hn
  have hb := sourceCtmc_arrivals_unbounded (fun k ω => C.chain.trajectory ω k) C.waits ω hp hn
  funext t
  exact (sourceCtmc_actual_reconstruction_all_times C d ω hp hb t).symm

end ProSto.Poisson
