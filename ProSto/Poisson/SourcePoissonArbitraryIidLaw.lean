import ProSto.Poisson.SourcePoissonShiftedProcessLaw

/-! Original arbitrary-space iid exponential construction for
`pps-markov-faible`. Canonical conclusions are transported through the
actual infinite waiting-sequence law, which is derived from iid inputs. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- Independence pulls back through an actual measurable law equality. -/
theorem sourcePoisson_independent_pullback
    {Ω W A B : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) (μ : Measure W) (Z : Ω → W) (hZ : Measurable Z)
    (hlaw : P.map Z = μ) (f : W → A) (g : W → B)
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g μ) :
    IndepFun (fun ω => f (Z ω)) (fun ω => g (Z ω)) P := by
  have hm (S : Set W) (hS : MeasurableSet S) : P (Z ⁻¹' S) = μ S := by
    rw [← Measure.map_apply hZ hS, hlaw]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  change P (Z ⁻¹' (f ⁻¹' U ∩ g ⁻¹' V)) = P (Z ⁻¹' (f ⁻¹' U)) * P (Z ⁻¹' (g ⁻¹' V))
  rw [hm _ ((hU.preimage hf).inter (hV.preimage hg)), hm _ (hU.preimage hf), hm _ (hV.preimage hg)]
  exact hi.measure_inter_preimage_eq_mul U V hU hV

/-- The original actual count process built from the given waiting variables. -/
def sourcePoissonIidPath {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0 → ℕ :=
  sourcePoissonPath (fun i => E i ω)

/-- The original full natural observed past. -/
def sourcePoissonIidPast {Ω : Type*} (E : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    {u : ℝ≥0 // u ≤ s} → ℕ := sourcePoissonPast s (fun i => E i ω)

/-- The original actual shifted process. -/
def sourcePoissonIidShift {Ω : Type*} (E : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℕ :=
  sourcePoissonShiftedPath s (fun i => E i ω)

/-- The actual whole path has its canonical PPS law, with no path-law input. -/
theorem sourcePoisson_iid_path_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    HasLaw (sourcePoissonIidPath E) (sourcePoissonProcessLaw rate) P := by
  have hw := sourcePoisson_iid_wait_sequence_law P E hE rate hr hlaw hind
  have hp : HasLaw sourcePoissonPath (sourcePoissonProcessLaw rate) (sourcePoissonWaitLaw rate) :=
    ⟨measurable_sourcePoissonPath.aemeasurable, rfl⟩
  exact hp.fun_comp hw

/-- The whole shifted path has the same PPS law from the original iid inputs. -/
theorem sourcePoisson_iid_shifted_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    HasLaw (sourcePoissonIidShift E s) (sourcePoissonProcessLaw rate) P :=
  (sourcePoisson_shifted_process_law rate hr s).fun_comp
    (sourcePoisson_iid_wait_sequence_law P E hE rate hr hlaw hind)

/-- Actual shifted process independence from the entire original natural past. -/
theorem sourcePoisson_iid_shifted_independent_past
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    IndepFun (sourcePoissonIidShift E s) (sourcePoissonIidPast E s) P := by
  exact sourcePoisson_independent_pullback P (sourcePoissonWaitLaw rate)
    (fun ω i => E i ω) (measurable_pi_iff.mpr hE)
    (sourcePoisson_iid_wait_sequence_law P E hE rate hr hlaw hind).map_eq
    (sourcePoissonShiftedPath s) (sourcePoissonPast s)
    (measurable_sourcePoissonShiftedPath s) (measurable_sourcePoissonPast s)
    (sourcePoisson_shifted_independent_past rate hr s)

end ProSto.Poisson
