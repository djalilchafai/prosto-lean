import ProSto.Poisson.CtmcActualMarkedLawUniqueness

/-! A measurable whole-path reconstruction from marked jump times. The
actual reconstruction identity is proved separately from original clocks;
it is not an assumption in generator uniqueness. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {E : Type*} [MeasurableSpace E]

def sourceCtmcMarkTime : (E × ℝ) ⊕ Unit → ℝ≥0∞ :=
  Sum.elim (fun q => ENNReal.ofReal q.2) (fun _ => ∞)

def sourceCtmcMarkState (d : E) : (E × ℝ) ⊕ Unit → E := Sum.elim Prod.fst (fun _ => d)

theorem sourceCtmcMarkTime_measurable : Measurable (sourceCtmcMarkTime (E := E)) :=
  (ENNReal.measurable_ofReal.comp measurable_snd).sumElim measurable_const

theorem sourceCtmcMarkState_measurable (d : E) : Measurable (sourceCtmcMarkState d) :=
  measurable_fst.sumElim measurable_const

def sourceCtmcMarkBeyond (t : ℝ≥0) (z : ℕ → (E × ℝ) ⊕ Unit) (n : ℕ) : Prop :=
  (∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (z k)) → (t : ℝ≥0∞) < sourceCtmcMarkTime (z n)

theorem sourceCtmcMarkBeyond_exists (t : ℝ≥0) (z : ℕ → (E × ℝ) ⊕ Unit) :
    ∃ n,sourceCtmcMarkBeyond t z n := by
  by_cases h : ∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (z k)
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,fun _ => hn⟩
  · exact ⟨0,fun he => (h he).elim⟩

def sourceCtmcMarkCut (t : ℝ≥0) (z : ℕ → (E × ℝ) ⊕ Unit) : ℕ :=
  Nat.find (sourceCtmcMarkBeyond_exists t z)

theorem sourceCtmcMarkCut_measurable (t : ℝ≥0) : Measurable (sourceCtmcMarkCut (E := E) t) := by
  apply measurable_find
  intro n
  have hm (k : ℕ) : MeasurableSet {z : ℕ → (E × ℝ) ⊕ Unit |
      (t : ℝ≥0∞) < sourceCtmcMarkTime (z k)} :=
    measurableSet_lt measurable_const (sourceCtmcMarkTime_measurable.comp (measurable_pi_apply k))
  have hE : MeasurableSet {z : ℕ → (E × ℝ) ⊕ Unit | ∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (z k)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion hm
  have he : {z : ℕ → (E × ℝ) ⊕ Unit | sourceCtmcMarkBeyond t z n} =
      {z | ∃ k,(t : ℝ≥0∞) < sourceCtmcMarkTime (z k)}ᶜ ∪
        {z | (t : ℝ≥0∞) < sourceCtmcMarkTime (z n)} := by
    ext z
    simp [sourceCtmcMarkBeyond,imp_iff_not_or]
  rw [he]
  exact hE.compl.union (hm n)

def sourceCtmcReconstructPath (d : E) (z : ℕ → (E × ℝ) ⊕ Unit) (t : ℝ≥0) : E :=
  sourceCtmcMarkState d (z (sourceCtmcMarkCut t z).pred)

theorem sourceCtmcReconstructPath_measurable (d : E) : Measurable (sourceCtmcReconstructPath d) := by
  apply measurable_pi_iff.mpr
  intro t
  have hev : Measurable (fun p : (ℕ → (E × ℝ) ⊕ Unit) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
  exact (sourceCtmcMarkState_measurable d).comp (hev.comp
    (measurable_id.prodMk ((measurable_of_countable Nat.pred).comp (sourceCtmcMarkCut_measurable t))))

/-- Thresholds of the actual embedded clock count actual state changes
before the original global-step clock's counting index. -/
theorem sourceCtmcEmbeddedClock_threshold (z : ℕ → E) (w : ℕ → ℝ)
    (hp : ∀ k,0 < w k) (hb : ∀ b : ℝ,∃ k,b < sourcePoissonArrival w k) (t : ℝ≥0) (n : ℕ) :
    sourceCtmcEmbeddedClock z w n ≤ (t : ℝ≥0∞) ↔ n ≤ sourceCtmcChangeCount z (sourcePoissonCount w t) := by
  rw [← sourceCtmcEmbeddedIndex_le_iff]
  cases hU : sourceCtmcEmbeddedIndex z n with
  | top => simp [sourceCtmcEmbeddedClock,hU,sourceCtmcClockAt]
  | coe u =>
    change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) ≤ (t : ℝ≥0∞) ↔
      (u : WithTop ℕ) ≤ (sourcePoissonCount w t : WithTop ℕ)
    rw [hU]
    have hleft : sourceCtmcClockAt w (u : WithTop ℕ) ≤ (t : ℝ≥0∞) ↔
        sourcePoissonArrival w u ≤ (t : ℝ) :=
      (Iff.of_eq (congrArg (fun s : ℝ≥0∞ => s ≤ (t : ℝ≥0∞))
        (sourceCtmcClockAt_eq_arrivalNN w hp u))).trans ENNReal.coe_le_coe
    exact hleft.trans ((sourceCtmcCount_threshold w hp hb u t).trans WithTop.coe_le_coe.symm)

end ProSto.Poisson
