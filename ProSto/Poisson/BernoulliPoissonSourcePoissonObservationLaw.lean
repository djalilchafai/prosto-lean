import ProSto.Poisson.BernoulliPoissonSourceObservationLaw
import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw

/-! Identify the limiting increment-product law with the actual original
PPS observation law, using the accepted counting-to-increments construction. -/
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

@[fun_prop] theorem sourcePoissonCount_measurable_of_waits
    {Ω : Type*} [MeasurableSpace Ω] (E : ℕ → Ω → ℝ)
    (hE : ∀ l, Measurable (E l)) (t : ℝ) :
    Measurable (fun ω => sourcePoissonCount (fun l => E l ω) t) :=
  (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hE)

def sourcePoissonObservationVector {Ω : Type*} {k : ℕ} (E : ℕ → Ω → ℝ)
    (t : Fin (k+1) → ℝ) (ω : Ω) (i : Fin k) : ℕ :=
  sourcePoissonCount (fun l => E l ω) (t i.succ)

@[fun_prop] theorem sourcePoissonObservationVector_measurable
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (E : ℕ → Ω → ℝ)
    (hE : ∀ l, Measurable (E l)) (t : Fin (k+1) → ℝ) :
    Measurable (sourcePoissonObservationVector E t) :=
  measurable_pi_iff.mpr (fun _i => (measurable_sourcePoissonCount _).comp (measurable_pi_iff.mpr hE))

theorem sourcePoisson_grid_observation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    {k : ℕ} (t : Fin (k+1) → ℝ) (ht : Monotone t) (ht0 : t 0=0) :
    HasLaw (sourcePoissonObservationVector E t)
      ((sourcePoissonFiniteIncrementLaw t rate).map sourceNatPrefixSum) P := by
  have htpos (i : Fin (k+1)) : 0 ≤ t i := by simpa only [ht0] using ht (Fin.zero_le i)
  let u : Fin (k+1) → ℝ≥0 := fun i => ⟨t i, htpos i⟩
  have hu : Monotone u := fun i j hij => by exact_mod_cast ht hij
  have hinc (i : Fin k) :
      HasLaw (fun ω => sourcePoissonIidPath E ω (u i.succ) - sourcePoissonIidPath E ω (u i.castSucc))
        (poissonMeasure (Real.toNNReal (rate*(t i.succ-t i.castSucc)))) P := by
    exact pps_counting_increment_poisson_law P E hE rate hr hlaw hind _ _ (hu (Fin.castSucc_le_succ i))
  have hj : HasLaw (fun ω (i : Fin k) =>
      sourcePoissonIidPath E ω (u i.succ) - sourcePoissonIidPath E ω (u i.castSucc))
      (sourcePoissonFiniteIncrementLaw t rate) P :=
    (pps_counting_increment_families_independent P E hE rate hr hlaw hind k u hu).hasLaw_pi hinc
  have hp := (hasLaw_map (P := sourcePoissonFiniteIncrementLaw t rate)
    (X := sourceNatPrefixSum) (by fun_prop)).comp hj
  apply hp.congr
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  funext i
  let a : Fin (k+1) → ℕ := fun j => sourcePoissonIidPath E ω (u j)
  have ha : Monotone a := by
    intro j l hjl
    exact sourcePoissonCount_mono _ _ _ (htpos j) (ht hjl) hw.1 hw.2
  have ha0 : a 0=0 := by
    change sourcePoissonCount (fun l => E l ω) (t 0) = 0
    rw [ht0]
    exact sourcePoissonCount_zero _ hw.1 hw.2
  exact (sourceNatGrid_difference_prefix a ha ha0 i).symm

end ProSto.Poisson
