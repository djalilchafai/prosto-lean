import ProSto.Markov.SourceMarkovStoppedSpace
import ProSto.Markov.AbsorptionIonescuTulceaPathLaw
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Original Markov data imply the unbounded one-step conditional mean

Source: `ch-markov.tex:mark-mart`, proof by the actual one-step law. The
history/next-state joint law is derived from primitive conditional history
probabilities, including null histories, then identified with the actual row
kernel. Integrable real tests need not be bounded or row-integrable everywhere.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] in
theorem source_transitionRowMeasure_singleton (K : E → E → ℝ≥0∞) (x y : E) :
    transitionRowMeasure K x {y} = K x y := by
  classical
  rw [transitionRowMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

def sourceHistoryTransitionKernel (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Kernel (Fin (n + 1) → E) E :=
  Kernel.ofFunOfCountable (fun a => transitionRowMeasure S.transition (a (Fin.last n)))

instance sourceHistoryTransitionKernel_isMarkov (S : SourceMarkovProcess Ω E) (n : ℕ) :
    IsMarkovKernel (sourceHistoryTransitionKernel S n) :=
  ⟨fun a => transitionRowMeasure_isProbability S.transition S.transition_row_sum (a (Fin.last n))⟩

omit [Countable E] [MeasurableSingletonClass E] in
theorem sourceMarkovProcess_history_next_joint (S : SourceMarkovProcess Ω E)
    (n : ℕ) (a : Fin (n + 1) → E) (y : E) :
    S.measure {ω | (∀ i : Fin (n + 1), S.trajectory ω i.val = a i) ∧
      S.trajectory ω (n + 1) = y} =
      S.transition (a (Fin.last n)) y *
        S.measure {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i} := by
  let := S.probability
  let A := {ω | ∀ i : Fin (n + 1), S.trajectory ω i.val = a i}
  let B := {ω | (∀ i : Fin (n + 1), S.trajectory ω i.val = a i) ∧
    S.trajectory ω (n + 1) = y}
  by_cases hz : S.measure A = 0
  · have hb : S.measure B = 0 := measure_mono_null (fun _ h => h.1) hz
    change S.measure B = _ * S.measure A
    rw [hb, hz, mul_zero]
  · have hc := S.markov_conditional n a y hz
    have hfin : S.measure A ≠ ⊤ := measure_ne_top _ _
    have hmul := congrArg (fun z => z * S.measure A) hc
    rw [ENNReal.div_mul_cancel hz hfin] at hmul
    exact hmul

/-- The actual full-history/next-state joint law is the primitive row kernel product. -/
theorem sourceMarkovProcess_history_next_law (S : SourceMarkovProcess Ω E) (n : ℕ) :
    S.measure.map (fun ω => (generalPathPrefix S.trajectory n ω, S.trajectory ω (n + 1))) =
      S.measure.map (generalPathPrefix S.trajectory n) ⊗ₘ sourceHistoryTransitionKernel S n := by
  let := S.probability
  have hh : Measurable (generalPathPrefix S.trajectory n) :=
    measurable_pi_iff.mpr (fun i => sourceMarkovProcess_coordinate_measurable S i.val)
  have hy := sourceMarkovProcess_coordinate_measurable S (n + 1)
  apply Measure.ext_of_singleton
  rintro ⟨a, y⟩
  rw [Measure.map_apply (hh.prodMk hy) (measurableSet_singleton (a, y))]
  have he : (fun ω => (generalPathPrefix S.trajectory n ω, S.trajectory ω (n + 1))) ⁻¹' {(a, y)} =
      {ω | (∀ i : Fin (n + 1), S.trajectory ω i.val = a i) ∧ S.trajectory ω (n + 1) = y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    rw [funext_iff]
    rfl
  rw [he, sourceMarkovProcess_history_next_joint]
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod
    (measurableSet_singleton a) (measurableSet_singleton y), lintegral_singleton]
  change _ = transitionRowMeasure S.transition (a (Fin.last n)) {y} *
    S.measure.map (generalPathPrefix S.trajectory n) {a}
  rw [source_transitionRowMeasure_singleton, Measure.map_apply hh (measurableSet_singleton a)]
  congr 1
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
  rfl

/-- The literal transition expectation Pf. -/
def sourceMarkovTransitionAverage (S : SourceMarkovProcess Ω E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂transitionRowMeasure S.transition x

/-- Unbounded integrable tests give the original conditional Markov mean,
with no row-integrability or conditional-law formula added as a premise. -/
theorem sourceMarkovProcess_condExp_integrable_next
    (S : SourceMarkovProcess Ω E) (n : ℕ) (f : E → ℝ)
    (hi : Integrable (fun ω => f (S.trajectory ω (n + 1))) S.measure) :
    letI : IsProbabilityMeasure S.measure := S.probability
    S.measure[fun ω => f (S.trajectory ω (n + 1)) | sourceMarkovProcessFiltration S n] =ᵐ[S.measure]
      fun ω => sourceMarkovTransitionAverage S f (S.trajectory ω n) := by
  let := S.probability
  let : Nonempty E := (nonempty_of_isProbabilityMeasure S.measure).map (fun ω => S.trajectory ω 0)
  have hh : Measurable (generalPathPrefix S.trajectory n) :=
    measurable_pi_iff.mpr (fun i => sourceMarkovProcess_coordinate_measurable S i.val)
  have hy := sourceMarkovProcess_coordinate_measurable S (n + 1)
  have hk := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hh hy
    (sourceMarkovProcess_history_next_law S n)
  have hka := ae_of_ae_map hh.aemeasurable hk
  have hc := condExp_ae_eq_integral_condDistrib hh hy.aemeasurable
    (measurable_of_countable f).stronglyMeasurable hi
  filter_upwards [hc, hka] with ω hc hk
  rw [hk] at hc
  exact hc

end ProSto.Markov
