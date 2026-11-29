import ProSto.Gaussian.HeatSourceLongTimeLaws
import Mathlib.Probability.ConditionalProbability

/-! The two displayed probability calculations in the proof of the Gaussian
heat law's large-time limit, `ch-gaussiennes.tex`, lines 526–534. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProSto.Gaussian

variable {n : ℕ} {Ω : ℝ≥0 → Type*} [∀ t, MeasurableSpace (Ω t)]
    {P : (t : ℝ≥0) → Measure (Ω t)} {Z : (t : ℝ≥0) → Ω t → EuclideanSpace ℝ (Fin n)}
    (hZ : ∀ t, Measurable (Z t))
    (hlaw : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t))

include hZ hlaw

private theorem heat_preimage_mass (t : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) : P t (Z t ⁻¹' S) = sourceHeatLaw n t S := by
  rw [← Measure.map_apply (hZ t) hS, (hlaw t).map_eq, sourceHeatLaw_eq_multivariateGaussian]

/-- The mass of a bounded Borel set is the printed prefactor times its
Gaussian profile integral. In positive dimension this mass tends to zero. -/
theorem heat_observation_borel_mass_calculation (hn : 0 < n)
    {I : Set (EuclideanSpace ℝ (Fin n))} (hI : MeasurableSet I) (hb : Bornology.IsBounded I) :
    (∀ t > 0, (P t (Z t ⁻¹' I)).toReal = (2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2) *
      ∫ x in I, Real.exp (-‖x‖ ^ 2 / (2 * (t : ℝ)))) ∧
    Tendsto (fun t => (P t (Z t ⁻¹' I)).toReal) atTop (𝓝 0) := by
  simp_rw [heat_preimage_mass hZ hlaw _ hI]
  exact ⟨fun t ht => sourceHeatLaw_setMass n t ht I hI, sourceHeatLaw_longTime_mass n hn I hI hb⟩

/-- For every Borel subset J of I, its conditional probability is the ratio
of two profile integrals and converges to the ratio of the two volumes. -/
theorem heat_observation_conditional_borel_ratio
    {I J : Set (EuclideanSpace ℝ (Fin n))} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hJI : J ⊆ I) (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0) :
    let q := fun t => (((P t)[|Z t ⁻¹' I]) (Z t ⁻¹' J)).toReal
    (∀ t > 0, 0 < (P t (Z t ⁻¹' I)).toReal ∧
      q t = (∫ x in J, Real.exp (-‖x‖ ^ 2 / (2 * (t : ℝ)))) /
        ∫ x in I, Real.exp (-‖x‖ ^ 2 / (2 * (t : ℝ)))) ∧
    Tendsto q atTop (𝓝 ((volume J).toReal / (volume I).toReal)) := by
  dsimp only
  have heq (t : ℝ≥0) (ht : 0 < t) :
      (((P t)[|Z t ⁻¹' I]) (Z t ⁻¹' J)).toReal =
        (∫ x in J, sourceHeatProfile n t x) / ∫ x in I, sourceHeatProfile n t x := by
    rw [cond_apply ((hZ t) hI), inter_eq_right.mpr (preimage_mono hJI),
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      heat_preimage_mass hZ hlaw t hI, heat_preimage_mass hZ hlaw t hJ,
      sourceHeatLaw_setMass n t ht I hI, sourceHeatLaw_setMass n t ht J hJ]
    have hp := (sourceHeatPrefactor_pos n t ht).ne'
    have hd := (sourceHeatProfile_integral_pos n t I hb hpos).ne'
    field_simp
  refine ⟨fun t ht => ⟨?_, heq t ht⟩, ?_⟩
  · rw [heat_preimage_mass hZ hlaw t hI]
    exact sourceHeatLaw_setMass_pos n t ht I hI hb hpos
  · have hlim (S : Set (EuclideanSpace ℝ (Fin n))) (hs : Bornology.IsBounded S) :
        Tendsto (fun t => ∫ x in S, sourceHeatProfile n t x) atTop (𝓝 (volume S).toReal) := by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hs.measure_lt_top⟩
      simpa only [one_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        smul_eq_mul, mul_one] using sourceHeatProfile_integral_tendsto n (volume.restrict S)
          (fun _ => (1 : ℝ)) continuous_const 1 (by intro x; norm_num)
    apply ((hlim J (hb.subset hJI)).div (hlim I hb)
      (ENNReal.toReal_ne_zero.mpr ⟨hpos, hb.measure_lt_top.ne⟩)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht using (heq t ht).symm

end ProSto.Gaussian
