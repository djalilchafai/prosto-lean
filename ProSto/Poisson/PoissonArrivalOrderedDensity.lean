import ProSto.Poisson.PoissonArrivalVectorDensityTransport

/-! Source `stato` (i): the determinant-one density reduces to
rate^(n+1) exp(-rate*t_last) on the strict ordered-arrival cone. Boundaries
are removed using actual Lebesgue-null coordinate hyperplanes. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonArrivalOrderedDensity (rate : ℝ) (n : ℕ) (t : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  if 0 < t 0 ∧ StrictMono t then
    ENNReal.ofReal (rate^(n+1) * Real.exp (-(rate*t (Fin.last n)))) else 0

private theorem poisson_wait_coordinates_nonzero_ae (m : ℕ) :
    ∀ᵐ w : Fin m → ℝ ∂volume, ∀ i, w i ≠ 0 := by
  classical
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  have he : {w : Fin m → ℝ | ¬w i ≠ 0} =
      Set.univ.pi (fun j => if j = i then ({0} : Set ℝ) else Set.univ) := by
    ext w
    simp
  rw [he, volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem poisson_arrival_inverse_coordinates_nonzero_ae (n : ℕ) :
    ∀ᵐ t : Fin (n+1) → ℝ ∂volume,
      ∀ i, (poissonArrivalTriangularEquiv (n+1)).symm t i ≠ 0 := by
  let e := (poissonArrivalTriangularEquiv (n+1)).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := poissonArrivalTriangularEquiv_preserves_volume (n+1)
  apply ae_all_iff.mpr
  intro i
  have hp : MeasurableSet {t : Fin (n+1) → ℝ | e.symm t i ≠ 0} := by
    have hm := (measurableSet_eq_fun ((measurable_pi_apply i).comp e.symm.measurable)
      (measurable_const : Measurable (fun _ : Fin (n+1) → ℝ => (0 : ℝ)))).compl
    simpa only [Set.compl_ofPred, Function.comp_def] using hm
  rw [← he.map_eq]
  apply (ae_map_iff e.measurable.aemeasurable hp).mpr
  filter_upwards [poisson_wait_coordinates_nonzero_ae (n+1)] with w hw
  simpa only [MeasurableEquiv.symm_apply_apply] using hw i

/-- The source ordered-arrival density, as an actual AE density identity. -/
theorem poisson_arrival_product_pdf_ordered (rate : ℝ) (hr : 0 < rate) (n : ℕ) :
    (fun t : Fin (n+1) → ℝ =>
      ∏ i, exponentialPDF rate ((poissonArrivalTriangularEquiv (n+1)).symm t i)) =ᵐ[volume]
        poissonArrivalOrderedDensity rate n := by
  classical
  filter_upwards [poisson_arrival_inverse_coordinates_nonzero_ae n] with t hn
  let w := (poissonArrivalTriangularEquiv (n+1)).symm t
  have hcone := poissonArrivalTriangularInverse_positive_iff n t
  by_cases hp : ∀ i, 0 < w i
  · have hord : 0 < t 0 ∧ StrictMono t := hcone.mp hp
    rw [poissonArrivalOrderedDensity, ite_eq_left hord]
    have hf (i : Fin (n+1)) : exponentialPDF rate (w i) =
        ENNReal.ofReal (rate * Real.exp (-(rate*w i))) := exponentialPDF_of_nonneg (hp i).le
    change (∏ i, exponentialPDF rate (w i)) = _
    simp_rw [hf]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg hr.le (Real.exp_nonneg _))]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    rw [show (∑ i, -(rate*w i)) = -(rate * ∑ i, w i) by rw [Finset.mul_sum, Finset.sum_neg_distrib]]
    have hsum : (∑ i, w i) = t (Fin.last n) := poissonArrivalTriangularInverse_sum n t
    rw [hsum]
  · have hnot : ¬ (0 < t 0 ∧ StrictMono t) := fun h => hp (hcone.mpr h)
    rw [poissonArrivalOrderedDensity, ite_eq_right hnot]
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hneg : w i < 0 := lt_of_le_of_ne hi (hn i)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact exponentialPDF_of_neg hneg

/-- Clause (i) for the original actual arrival vector. -/
theorem sourcePoisson_arrival_vector_has_ordered_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P.map (fun ω (i : Fin (n+1)) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
      volume.withDensity (poissonArrivalOrderedDensity rate n) := by
  rw [sourcePoisson_arrival_vector_transported_density P E hE rate hr hlaw hind n]
  exact withDensity_congr_ae (poisson_arrival_product_pdf_ordered rate hr n)

end ProSto.Poisson
