import ProSto.Poisson.PoissonCountArrivalDensityCut
import ProSto.Poisson.PoissonArrivalGammaLaw
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonResidualPath

/-! The actual count event agrees almost surely with the strict density
cut. This derives nonexplosion, positivity, and null jump-time boundaries
from the original iid exponential construction. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_arrival_avoids_time
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ n, sourcePoissonArrival (fun k => E k ω) (n+1) ≠ t := by
  apply ae_all_iff.mpr
  intro n
  apply ((sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n).ae_iff
    (p := fun x : ℝ => x ≠ t) (by fun_prop)).mpr
  rw [ae_iff]
  simp [gammaMeasure]

theorem sourcePoisson_count_event_arrival_cut
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    {ω | sourcePoissonCount (fun k => E k ω) t = n} =ᵐ[P]
      (fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
        fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))) ⁻¹'
          poissonCountArrivalCut n t := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind,
    sourcePoisson_arrival_avoids_time P E rate hr hlaw hind t] with ω hω hne
  apply propext
  rw [sourcePoissonCount_eq_iff_bracket _ t ht hω.1 hω.2 n]
  change (_ ≤ t ∧ t < _) ↔ (t < _ ∧ ∀ i : Fin n, _ < t)
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨hb, fun i => ?_⟩
    have hle := (sourcePoissonArrival_strictMono (fun k => E k ω) hω.1).monotone
      (show i.val+1 ≤ n by omega)
    exact lt_of_le_of_ne (hle.trans ha) (hne i.val)
  · rintro ⟨hb, ha⟩
    refine ⟨?_, hb⟩
    cases n with
    | zero => simpa [sourcePoissonArrival] using ht
    | succ n => simpa only [Fin.val_last] using (ha (Fin.last n)).le

end ProSto.Poisson
