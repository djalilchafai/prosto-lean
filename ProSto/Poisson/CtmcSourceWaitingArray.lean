import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.NonExplosionInfiniteLaplaceCriterionAssembly

/-! The literal state/global-step clock selection in ch-poisson.tex1420ff:
the wait after Z_k is E_(k+1)^(Z_k). Array index k denotes source k+1.
It is not silently replaced by the occurrence-ranked clock of an older model.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

def sourceCtmcWait (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  A (Z k ω, k) ω

def sourceCtmcHolding (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (sourceCtmcWait Z A k ω)

@[fun_prop] theorem sourceCtmcWait_measurable
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (k : ℕ) :
    Measurable (sourceCtmcWait Z A k) := by
  have hev : Measurable (fun p : ((S × ℕ) → ℝ) × (S × ℕ) => p.1 p.2) :=
    measurable_from_prod_countable_left (fun q => measurable_pi_apply q)
  exact hev.comp ((measurable_pi_iff.mpr hA).prodMk ((hZ k).prodMk measurable_const))

@[fun_prop] theorem sourceCtmcHolding_measurable
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (k : ℕ) :
    Measurable (sourceCtmcHolding Z A k) :=
  ENNReal.measurable_ofReal.comp (sourceCtmcWait_measurable Z hZ A hA k)

theorem sourceCtmc_waits_positive_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P, ∀ k, 0 < sourceCtmcWait Z A k ω := by
  have hq (q : S × ℕ) : ∀ᵐ ω ∂P, 0 < A q ω := by
    filter_upwards [sourcePoisson_wait_positive_ae P (fun _ => A q) (rate q.1) (hr q.1)
      (fun _ => hlaw q)] with ω hω
    exact hω 0
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  exact fun k => hω (Z k ω,k)

def sourceCtmcHistory {m : ℕ} (Z : ℕ → Ω → S) (ω : Ω) (i : Fin m) : S := Z i.val ω

def sourceCtmcFixedWaitVector {m : ℕ} (A : S × ℕ → Ω → ℝ) (z : Fin m → S)
    (ω : Ω) (i : Fin m) : ℝ := A (z i,i.val) ω

theorem sourceCtmc_globalStep_injective {m : ℕ} (z : Fin m → S) :
    Function.Injective (fun i : Fin m => (z i,i.val)) := by
  intro i j h
  exact Fin.ext (congrArg Prod.snd h)

theorem sourceCtmc_fixed_history_wait_law (P : Measure Ω) [IsProbabilityMeasure P]
    (A : S × ℕ → Ω → ℝ) (rate : S → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hi : iIndepFun A P)
    {m : ℕ} (z : Fin m → S) :
    HasLaw (sourceCtmcFixedWaitVector A z)
      (Measure.pi (fun i : Fin m => expMeasure (rate (z i)))) P :=
  (hi.precomp (sourceCtmc_globalStep_injective z)).hasLaw_pi (fun i => hlaw (z i,i.val))

theorem sourceCtmc_history_fixed_wait_independent (P : Measure Ω)
    (Z : ℕ → Ω → S) (_hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ)
    (hi : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    {m : ℕ} (z : Fin m → S) :
    IndepFun (sourceCtmcHistory (m := m) Z) (sourceCtmcFixedWaitVector A z) P := by
  exact hi.comp (φ := fun w : ℕ → S => fun i : Fin m => w i.val)
    (ψ := fun w : S × ℕ → ℝ => fun i : Fin m => w (z i,i.val))
    (by fun_prop) (by fun_prop)

end ProSto.Poisson
