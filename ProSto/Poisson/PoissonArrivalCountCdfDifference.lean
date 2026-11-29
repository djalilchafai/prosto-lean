import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Poisson.PoissonArrivalGammaLaw
import ProSto.Poisson.SourcePoissonClockNonexplosion
import Mathlib.Probability.CDF

/-! Source `stato` (iv): the actual positive-count event is the difference
of adjacent arrival CDFs. All path monotonicity/nonexplosion is derived from
the original iid exponential waiting hypotheses. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_count_cdf_difference
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (P {ω | sourcePoissonCount (fun i => E i ω) t = n+1}).toReal =
      cdf (gammaMeasure ((n : ℝ)+1) rate) t -
        cdf (gammaMeasure ((n : ℝ)+2) rate) t := by
  let T : ℕ → Ω → ℝ := fun k ω => sourcePoissonArrival (fun i => E i ω) k
  let A : Set Ω := {ω | T (n+1) ω ≤ t}
  let B : Set Ω := {ω | T (n+2) ω ≤ t}
  have hT (k : ℕ) : Measurable (T k) :=
    (measurable_sourcePoissonArrival k).comp (measurable_pi_iff.mpr hE)
  have hA : MeasurableSet A := measurableSet_le (hT _) measurable_const
  have hB : MeasurableSet B := measurableSet_le (hT _) measurable_const
  have hevent : {ω | sourcePoissonCount (fun i => E i ω) t = n+1} =ᵐ[P] A \ B := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    apply propext
    simpa only [A, B, T, Set.mem_sdiff, Set.mem_ofPred_eq, not_le, Nat.add_assoc] using
      sourcePoissonCount_eq_iff_bracket (fun i => E i ω) t ht hw.1 hw.2 (n+1)
  have hinter : A ∩ B =ᵐ[P] B := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    apply propext
    constructor
    · exact fun h => h.2
    · intro h
      have hm := (sourcePoissonArrival_strictMono (fun i => E i ω) hw.1).monotone
        (show n+1 ≤ n+2 by omega)
      exact ⟨hm.trans h, h⟩
  have hGa : HasLaw (T (n+1)) (gammaMeasure ((n : ℝ)+1) rate) P :=
    sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n
  have hGb : HasLaw (T (n+2)) (gammaMeasure ((n : ℝ)+2) rate) P := by
    have he : (((n+1 : ℕ) : ℝ)+1) = (n : ℝ)+2 := by push_cast; ring
    simpa only [he, Nat.add_assoc] using sourcePoisson_arrival_gamma_law P E rate hr hlaw hind (n+1)
  have hmassA : (P A).toReal = cdf (gammaMeasure ((n : ℝ)+1) rate) t := by
    let := isProbabilityMeasure_gammaMeasure (by positivity : 0 < (n : ℝ)+1) hr
    have hm : P A = gammaMeasure ((n : ℝ)+1) rate (Iic t) := by
      rw [← hGa.map_eq, Measure.map_apply_of_aemeasurable hGa.aemeasurable measurableSet_Iic]
      rfl
    exact (congrArg ENNReal.toReal hm).trans (cdf_eq_real _ _).symm
  have hmassB : (P B).toReal = cdf (gammaMeasure ((n : ℝ)+2) rate) t := by
    let := isProbabilityMeasure_gammaMeasure (by positivity : 0 < (n : ℝ)+2) hr
    have hm : P B = gammaMeasure ((n : ℝ)+2) rate (Iic t) := by
      rw [← hGb.map_eq, Measure.map_apply_of_aemeasurable hGb.aemeasurable measurableSet_Iic]
      rfl
    exact (congrArg ENNReal.toReal hm).trans (cdf_eq_real _ _).symm
  rw [measure_congr hevent]
  have hset : A \ B = A \ (A ∩ B) := by ext ω; simp
  rw [hset]
  change P.real (A \ (A ∩ B)) = _
  rw [measureReal_sdiff (Set.inter_subset_left) (hA.inter hB)]
  change (P A).toReal - (P (A ∩ B)).toReal = _
  rw [measure_congr hinter, hmassA, hmassB]

end ProSto.Poisson
