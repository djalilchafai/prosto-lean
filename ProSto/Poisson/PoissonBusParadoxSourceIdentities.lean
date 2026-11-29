import ProSto.Poisson.PoissonBusParadoxBoundary
import ProSto.Poisson.PoissonBusParadoxResidualIid

/-! Literal source interval partition and the origin of the backward-time
saturation atom. These identities use the actual count, including jumps. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_interval_partition (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    Icc (sourcePoissonArrival w (sourcePoissonCount w t))
        (sourcePoissonArrival w (sourcePoissonCount w t+1))=
      Icc (sourcePoissonArrival w (sourcePoissonCount w t)) t ∪
        Icc t (sourcePoissonArrival w (sourcePoissonCount w t+1)) := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  ext x
  simp only [mem_Icc,mem_union]
  constructor
  · rintro ⟨hl,hr⟩
    by_cases hx : x ≤ t
    · exact Or.inl ⟨hl,hx⟩
    · exact Or.inr ⟨(le_of_not_ge hx),hr⟩
  · rintro (⟨hl,hr⟩|⟨hl,hr⟩)
    · exact ⟨hl,hr.trans hb.2.le⟩
    · exact ⟨hb.1.trans hl,hr⟩

theorem poissonBus_backward_atom_event (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    poissonBusBackward t w=t ↔ t < sourcePoissonArrival w 1 := by
  constructor
  · intro hU
    have ha : sourcePoissonArrival w (sourcePoissonCount w t)=0 := by
      dsimp [poissonBusBackward] at hU
      linarith
    have hN : sourcePoissonCount w t=0 := by
      by_contra hh
      have hg := sourcePoissonArrival_strictMono w hp (Nat.pos_of_ne_zero hh)
      have hz : sourcePoissonArrival w 0=0 := by simp [sourcePoissonArrival]
      rw [hz,ha] at hg
      exact lt_irrefl _ hg
    have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
    simpa only [hN,zero_add] using hb.2
  · intro hfirst
    have hN : sourcePoissonCount w t=0 := by
      apply (sourcePoissonCount_eq_iff_bracket w t ht hp hu 0).mpr
      exact ⟨by simpa [sourcePoissonArrival] using ht,hfirst⟩
    simp [poissonBusBackward,hN,sourcePoissonArrival]

theorem poissonBus_original_atom_event_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    {ω | poissonBusBackward t (fun i => E i ω)=t} =ᵐ[P]
      {ω | t < sourcePoissonArrival (fun i => E i ω) 1} := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  exact propext (poissonBus_backward_atom_event _ t ht hw.1 hw.2)

theorem poissonBus_window_count_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t u v : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v) :
    HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) (t+v)-
      sourcePoissonCount (fun i => E i ω) (t-u))
      (poissonMeasure (Real.toNNReal (rate*(u+v)))) P := by
  have hi := pps_counting_increment_poisson_law P E hE rate hr hlaw hind
    (⟨t-u,by linarith⟩ : ℝ≥0) (⟨t+v,by linarith⟩ : ℝ≥0) (by change t-u ≤ t+v; linarith)
  change HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) (t+v)-
    sourcePoissonCount (fun i => E i ω) (t-u))
      (poissonMeasure (Real.toNNReal (rate*((t+v)-(t-u))))) P at hi
  have he : rate*((t+v)-(t-u))=rate*(u+v) := by ring
  rw [he] at hi
  exact hi

end ProSto.Poisson
