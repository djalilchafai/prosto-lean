import ProSto.Markov.FiniteSetTraceObservedTransition
import ProSto.Markov.FiniteSetTracePositiveRecurrence

/-! `critrecpos`: the observed sequence X_(T^k) is a primitive source Markov
chain on F. The trajectory is the actual observed trace; stochastic rows,
initial atoms and conditional transitions have all been derived. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem actualFiniteSetTraceInF_initial_ae (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E) (root : F) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,actualFiniteSetTraceInF F root ω 0=root := by
  letI := (canonicalSourceLawFrom K hK root).probability
  have hzero : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK root).measure,ω 0=root.val := by
    apply (mem_ae_iff_prob_eq_one
      ((measurableSet_singleton root.val).preimage (measurable_pi_apply 0))).mpr
    change (canonicalSourceLawFrom K hK root).measure {ω | ω 0=root.val}=1
    rw [(canonicalSourceLawFrom K hK root).initial_atom,
      canonicalSourceLawFrom_initial_self K hK root]
  filter_upwards [hzero] with ω hω
  simpa only [hω] using actualFiniteSetTraceInF_of_finite F root ω 0 0
    (actualSuccessiveSetReturn_zero F ω) (by rw [hω]; exact root.prop)

/-- The original primitive Markov definition for the actual embedded trace.
No trace-law or trace-Markov contract is a premise. -/
def actualFiniteSetTraceSourceProcess (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    SourceMarkovProcess (ℕ → E) F := by
  let μ := (canonicalSourceLawFrom K hK root).measure
  letI := (canonicalSourceLawFrom K hK root).probability
  exact {
    measure := μ
    probability := inferInstance
    trajectory := actualFiniteSetTraceInF F root
    measurable_trajectory := actualFiniteSetTraceInF_measurable F root
    initialLaw := constructCmPointInitialLaw root
    initialLaw_sum := constructCmPointInitialLaw_sum root
    transition := finiteSetTraceTransition K hK F
    transition_row_sum := finiteSetTraceTransition_row_sum K hK F hmean
    initial_atom := by
      intro y
      have he : {ω : ℕ → E | actualFiniteSetTraceInF F root ω 0=y}=ᵐ[μ]
          {ω | root=y} := by
        filter_upwards [actualFiniteSetTraceInF_initial_ae K hK F root] with ω hω
        simp only [Set.mem_ofPred_eq,hω]
      rw [measure_congr he]
      by_cases hy : y=root
      · subst y
        simp [μ,constructCmPointInitialLaw]
      · have hr : root≠y := Ne.symm hy
        simp [μ,hy,hr,constructCmPointInitialLaw]
    markov_conditional := by
      intro k a y hpos
      rw [actualFiniteSetTraceInF_history_next_factorization K hK F hmean root k a y,
        mul_comm,ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)] }

/-- The law of the actual observed trace is the literal canonical F-chain
law with the derived first-hit kernel. -/
theorem actualFiniteSetTrace_pathLaw (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F) :
    Measure.map (actualFiniteSetTraceInF F root) (canonicalSourceLawFrom K hK root).measure=
      (canonicalSourceLawFrom (finiteSetTraceTransition K hK F)
        (finiteSetTraceTransition_row_sum K hK F hmean) root).measure := by
  exact sourceMarkovProcess_map_eq_canonical (actualFiniteSetTraceSourceProcess K hK F hmean root) root

end ProSto.Markov
