import ProSto.Poisson.PoissonIndependentCoordinatesNoTies
import ProSto.Poisson.PoissonSortingChambers
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual iid uniform coordinates and their sorted law. Uniform intervals
use open endpoints, whose boundary is Lebesgue null. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonUniformIntervalLaw (t : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Ioo 0 t)

/-- The open-endpoint convention is exactly the source's uniform law on [0,t]. -/
theorem poissonUniformIntervalLaw_eq_closed (t : ℝ) :
    poissonUniformIntervalLaw t = ProbabilityTheory.cond volume (Icc 0 t) := by
  have he : Ioo (0 : ℝ) t =ᵐ[volume] Icc 0 t := Ioo_ae_eq_Icc
  rw [poissonUniformIntervalLaw, ProbabilityTheory.cond, ProbabilityTheory.cond,
    measure_congr he, Measure.restrict_congr_set he]

instance poissonUniformIntervalLaw_probability (t : ℝ) [Fact (0 < t)] :
    IsProbabilityMeasure (poissonUniformIntervalLaw t) := by
  apply cond_isProbabilityMeasure_of_finite
  · simp [Real.volume_Ioo, Fact.out]
  · simp [Real.volume_Ioo]

instance poissonUniformIntervalLaw_atomless (t : ℝ) :
    NullSingletonClass (poissonUniformIntervalLaw t) := by
  constructor
  intro x
  have hz : volume ({x} ∩ Ioo 0 t) = 0 := measure_mono_null Set.inter_subset_left (measure_singleton x)
  simp [poissonUniformIntervalLaw, ProbabilityTheory.cond, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_singleton x), hz]

def poissonUniformOrderStatisticLaw (n : ℕ) (t : ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw t)).map (poissonUniformSort n)

theorem poisson_uniform_product_density (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw t) =
      (ENNReal.ofReal t)⁻¹ ^ n • volume.restrict (Set.univ.pi (fun _ : Fin n => Ioo 0 t)) := by
  let : Fact (0 < t) := ⟨ht⟩
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have he : (Set.univ.pi s) ∩ Set.univ.pi (fun _ : Fin n => Ioo 0 t) =
      Set.univ.pi (fun i => s i ∩ Ioo 0 t) := by ext w; simp; aesop
  rw [he, volume_pi, Measure.pi_pi]
  simp only [poissonUniformIntervalLaw, ProbabilityTheory.cond, Measure.smul_apply,
    Measure.restrict_apply (hs _), Real.volume_Ioo, sub_zero]
  simp only [smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem poisson_uniform_sort_chamber (n : ℕ) (t : ℝ) (ht : 0 < t) :
    poissonUniformOrderStatisticLaw n t =
      (n.factorial : ℕ) • (Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw t)).restrict
        {w | StrictMono w} := by
  let : Fact (0 < t) := ⟨ht⟩
  apply poisson_sort_map_chamber
  · intro σ
    have h := (measurePreserving_piCongrLeft
      (fun _ : Fin n => poissonUniformIntervalLaw t) σ.symm).map_eq
    convert h using 1
    congr 1
    funext w i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · exact poisson_product_coordinates_no_ties n (poissonUniformIntervalLaw t)

end ProSto.Poisson
