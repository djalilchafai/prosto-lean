import ProSto.Poisson.PoissonBusParadoxLengthTail
import ProSto.Poisson.PoissonBusParadoxBoundary

/-! The random interval index genuinely depends on the original waiting
sequence at every positive observation time; randomness alone is not used
as a substitute for the derived selected-interval law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_count_dependent_on_waits
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 < t) :
    ¬IndepFun (fun ω => sourcePoissonCount (fun i => E i ω) t) (fun ω i => E i ω) P := by
  intro hi
  have hc := hi.comp measurable_id (measurable_pi_apply 0)
  have hh := hc.measure_inter_preimage_eq_mul ({0} : Set ℕ) (Ioi t)
    (measurableSet_singleton 0) measurableSet_Ioi
  have he : ((fun ω => sourcePoissonCount (fun i => E i ω) t) ⁻¹' {0} ∩ E 0 ⁻¹' Ioi t)
      =ᵐ[P] {ω | sourcePoissonCount (fun i => E i ω) t=0} := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    apply propext
    change ((sourcePoissonCount (fun i => E i ω) t=0 ∧ t < E 0 ω) ↔
      sourcePoissonCount (fun i => E i ω) t=0)
    constructor
    · exact And.left
    · intro hn
      have hb := (sourcePoissonCount_eq_iff_bracket (fun i => E i ω) t ht.le hw.1 hw.2 0).mp hn
      exact ⟨hn,by simpa [sourcePoissonArrival] using hb.2⟩
  have hfirst : (P {ω | t < E 0 ω}).toReal=Real.exp (-rate*t) := by
    have hmass : P {ω | t < E 0 ω}=expMeasure rate (Ioi t) := by
      rw [← (hlaw 0).map_eq,Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable measurableSet_Ioi]
      rfl
    rw [hmass,ExponentialMemorylessnessForward.expMeasure_tail hr ht.le,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [neg_mul]
  have hrhs := congrArg ENNReal.toReal hh
  change (P ((fun ω => sourcePoissonCount (fun i => E i ω) t) ⁻¹' {0} ∩ E 0 ⁻¹' Ioi t)).toReal=
    (P ((fun ω => sourcePoissonCount (fun i => E i ω) t) ⁻¹' {0})*P (E 0 ⁻¹' Ioi t)).toReal at hrhs
  rw [measure_congr he,ENNReal.toReal_mul] at hrhs
  change (P {ω | sourcePoissonCount (fun i => E i ω) t=0}).toReal=
    (P {ω | sourcePoissonCount (fun i => E i ω) t=0}).toReal*(P {ω | t < E 0 ω}).toReal at hrhs
  rw [sourcePoisson_count_zero_probability P E rate hr hlaw hind t ht.le,hfirst] at hrhs
  have hpos := Real.exp_pos (-rate*t)
  have hlt : Real.exp (-rate*t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hprod := mul_pos hpos (sub_pos.mpr hlt)
  simp only [neg_mul] at hrhs hprod
  nlinarith

end ProSto.Poisson
