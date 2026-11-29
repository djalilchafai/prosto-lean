import ProSto.Markov.MeanVisitsActualFirstReturn
import ProSto.Markov.MeanVisitsActualChainFlow
import ProSto.Markov.MeanVisitsShiftComparison
import ProSto.Markov.SourceMarkovPathLawToConstructCm
import ProSto.Markov.ConstructCmWeakMarkovReturnSlice

/-!
# Mean occupation before the actual first return under a source Markov law

Source: `ch-markov.tex:rec-mux-inv`, (i) and (ii), lines 1732–1799.
Starting with the course's conditional finite-history Markov rule and initial
mass one at `x`, this module constructs the positive first return, proves its
survival measurability and AE first-return contract, derives the weak Markov
slice through the genuine canonical law, and assembles total mass and
subinvariance. AE positive return yields invariance. No first-return, cylinder
law, one-step slice, or canonical-law identity is assumed in these endpoints.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] in
/-- Starting with mass one at `x` gives the actual first-return contract AE. -/
theorem sourceChain_actualFirstReturn_ae
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1) :
    ∀ᵐ ω ∂L.measure,
      FirstReturnTimeAt (fun n ω => ω n) x (actualFirstReturn x) ω := by
  let := L.probability
  have hzero : ∀ᵐ ω ∂L.measure, ω 0 = x := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff
      ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
      ((L.initial_atom x).trans hx)
  filter_upwards [hzero] with ω hω
  exact actualFirstReturn_spec x ω hω

/-- The source finite-history conditional rule implies the actual survival
one-step identity; the canonical path-law equality is proved upstream. -/
theorem sourceChain_actualFirstReturn_step
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1) :
    WeakMarkovBeforeReturnStep L.measure (fun n ω => ω n)
      (actualFirstReturn x) L.transition := by
  have hFirst := sourceChain_actualFirstReturn_ae L x hx
  have hEq := sourceMarkovPathLaw_eq_constructCm L x
  rw [hEq] at hFirst ⊢
  exact constructCm_weakMarkov_beforeReturnStep L.initialLaw L.initialLaw_sum
    L.transition L.transition_row_sum x x (actualFirstReturn x) hFirst

/-- Source (i): the actual expected occupation has total mass equal to the
expected actual positive return time, with infinity allowed. -/
theorem sourceChain_meanVisits_total
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E) :
    (∑' y : E, meanVisitsBeforeReturn L.measure (fun n ω => ω n)
      (actualFirstReturn x) y) =
      ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω) ∂L.measure := by
  rw [← expectedReturnDuration_eq_lintegral_optionNatToENNReal]
  exact tsum_meanVisitsBeforeReturn_eq_expectedReturnDuration L.measure
    (fun n ω => ω n) (actualFirstReturn x)
    (measurableSet_before_actualFirstReturn x) (fun n => measurable_pi_apply n)

/-- Source (ii), the weak-Markov/Tonelli calculation for the genuine chain. -/
theorem sourceChain_meanVisits_flow
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1) (y : E) :
    expectedShiftedVisitsBeforeReturn L.measure (fun n ω => ω n)
      (actualFirstReturn x) y =
      ∑' z : E, L.transition z y * meanVisitsBeforeReturn L.measure
        (fun n ω => ω n) (actualFirstReturn x) z := by
  rw [expectedShiftedVisitsBeforeReturn_eq_eventSum L.measure
    (fun n ω => ω n) (actualFirstReturn x)
    (measurableSet_before_actualFirstReturn x) (fun n => measurable_pi_apply n)]
  rw [shiftedVisits_eq_kernelFlow_without_firstReturn L.measure
    (fun n ω => ω n) (actualFirstReturn x) L.transition
    (measurableSet_before_actualFirstReturn x) (fun n => measurable_pi_apply n)
    (sourceChain_actualFirstReturn_step L x hx)]
  apply tsum_congr
  intro z
  rw [meanVisitsBeforeReturn_eq_eventSum L.measure (fun n ω => ω n)
    (actualFirstReturn x) (measurableSet_before_actualFirstReturn x)
    (fun n => measurable_pi_apply n)]

/-- Source (ii): the mean occupation measure is subinvariant, with no
assumption of a finite mean return time or of almost-sure return. -/
theorem sourceChain_meanVisits_subinvariant
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1) (y : E) :
    (∑' z : E, L.transition z y * meanVisitsBeforeReturn L.measure
      (fun n ω => ω n) (actualFirstReturn x) z) ≤
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y := by
  classical
  rw [← sourceChain_meanVisits_flow L x hx y]
  apply lintegral_mono_ae
  filter_upwards [sourceChain_actualFirstReturn_ae L x hx] with ω hω
  have hFirst : IsFirstReturnTime (fun n (_ : Unit) => ω n) x
      (fun _ => actualFirstReturn x ω) := fun _ => hω
  exact shiftedVisitsBeforeReturnCount_le (fun n (_ : Unit) => ω n) x y
    (fun _ => actualFirstReturn x ω) hFirst ()

/-- Source (ii), recurrent case: AE positive return makes the occupation
measure invariant, even when its total mass is infinite. -/
theorem sourceChain_meanVisits_invariant_of_recurrent
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E)
    (hx : L.initialLaw x = 1)
    (hrec : ∀ᵐ ω ∂L.measure, ∃ n : ℕ, 0 < n ∧ ω n = x) (y : E) :
    (∑' z : E, L.transition z y * meanVisitsBeforeReturn L.measure
      (fun n ω => ω n) (actualFirstReturn x) z) =
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y := by
  classical
  rw [← sourceChain_meanVisits_flow L x hx y]
  apply lintegral_congr_ae
  filter_upwards [sourceChain_actualFirstReturn_ae L x hx, hrec] with ω hω hr
  have hFirst : IsFirstReturnTime (fun n (_ : Unit) => ω n) x
      (fun _ => actualFirstReturn x ω) := fun _ => hω
  have hfin : ∃ t, actualFirstReturn x ω = some t :=
    (actualFirstReturn_isSome_iff x ω).mpr hr
  have hEq := shiftedVisitsBeforeReturnCount_ae_eq (Measure.dirac ())
    (fun n (_ : Unit) => ω n) x y (fun _ => actualFirstReturn x ω) hFirst
    (Filter.Eventually.of_forall (fun _ => hfin))
  rw [MeasureTheory.ae_dirac_eq] at hEq
  exact Filter.eventually_pure.mp hEq

end ProSto.Markov
