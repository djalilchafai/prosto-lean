import ProSto.Poisson.SourcePoissonNaturalFiltration

/-! Actual post-stopping count and increment paths. On {T=∞} these are
explicitly zero; all source conclusions concern restrictions to {T<∞}.
Joint measurability is derived from the original total first-crossing search. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem measurable_sourcePoissonCount_joint :
    Measurable (fun p : (ℕ → ℝ) × ℝ => sourcePoissonCount p.1 p.2) := by
  classical
  unfold sourcePoissonCount
  apply measurable_find
  intro n
  change MeasurableSet {p : (ℕ → ℝ) × ℝ | p.2 < sourcePoissonArrival p.1 (n+1) ∨
    (n = 0 ∧ ∀ k, ¬p.2 < sourcePoissonArrival p.1 (k+1))}
  rw [Set.ofPred_or]
  apply MeasurableSet.union
  · exact measurableSet_lt measurable_snd ((measurable_sourcePoissonArrival _).comp measurable_fst)
  · by_cases hn : n = 0
    · simp only [hn, true_and]
      change MeasurableSet {p : (ℕ → ℝ) × ℝ | ∀ k, ¬p.2 < sourcePoissonArrival p.1 (k+1)}
      have hi := MeasurableSet.iInter fun k : ℕ =>
        (measurableSet_lt measurable_snd ((measurable_sourcePoissonArrival (k+1)).comp measurable_fst)).compl
      simpa only [Set.iInter_ofPred, Set.compl_ofPred, Function.comp_def] using hi
    · simp only [hn, false_and]
      exact MeasurableSet.empty

def sourcePoissonStoppedCount {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω) : ℕ :=
  if T ω = ∞ then 0 else sourcePoissonIidPath E ω (T ω).toNNReal

def sourcePoissonStoppedFuture {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (ω : Ω) (t : ℝ≥0) : ℕ :=
  if T ω = ∞ then 0 else sourcePoissonIidPath E ω ((T ω).toNNReal+t)

def sourcePoissonStoppedShift {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (ω : Ω) (t : ℝ≥0) : ℕ :=
  sourcePoissonStoppedFuture E T ω t - sourcePoissonStoppedCount E T ω

theorem sourcePoissonStoppedShift_at_finite_value {Ω : Type*}
    (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω) (s : ℝ≥0) (hs : T ω = (s : ℝ≥0∞)) :
    sourcePoissonStoppedShift E T ω = sourcePoissonIidShift E s ω := by
  funext t
  simp only [sourcePoissonStoppedShift, sourcePoissonStoppedFuture, sourcePoissonStoppedCount,
    hs, ENNReal.coe_ne_top, ite_false, ENNReal.toNNReal_coe, NNReal.coe_add,
    sourcePoissonIidShift, sourcePoissonShiftedPath, sourcePoissonIidPath, sourcePoissonPath]

theorem measurable_sourcePoissonStoppedFuture {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) : Measurable (sourcePoissonStoppedFuture E T) := by
  classical
  apply Measurable.of_eval
  intro t
  apply Measurable.ite ((measurableSet_singleton ∞).preimage hT) measurable_const
  exact measurable_sourcePoissonCount_joint.comp ((Measurable.of_eval hE).prodMk
    ((ENNReal.measurable_toNNReal.comp hT).add_const t).coe_nnreal_real)

theorem measurable_sourcePoissonStoppedCount {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) : Measurable (sourcePoissonStoppedCount E T) := by
  classical
  apply Measurable.ite ((measurableSet_singleton ∞).preimage hT) measurable_const
  exact measurable_sourcePoissonCount_joint.comp ((Measurable.of_eval hE).prodMk
    (ENNReal.measurable_toNNReal.comp hT).coe_nnreal_real)

theorem measurable_sourcePoissonStoppedShift {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) : Measurable (sourcePoissonStoppedShift E T) :=
  Measurable.of_eval fun t => ((measurable_pi_apply t).comp
    (measurable_sourcePoissonStoppedFuture E hE T hT)).sub
      (measurable_sourcePoissonStoppedCount E hE T hT)

end ProSto.Poisson
