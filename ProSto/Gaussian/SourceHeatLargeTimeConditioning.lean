import ProSto.Gaussian.HeatSourceLongTimeLaws
import Mathlib.Probability.ConditionalProbability

/-! The large-time dispersion and conditional uniformity of the Gaussian
heat laws, including conditioning of actual observations on their original
spaces, from `ch-gaussiennes.tex` lines 456–461. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

namespace ProSto.Gaussian

/-- Every Lebesgue-integrable real test disperses in positive dimension. -/
theorem canonical_heat_integrable_test_dispersion (n : ℕ) (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Integrable f) :
    Tendsto (fun t : ℝ≥0 => ∫ x, f x ∂multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0 => 2 * Real.pi * (t : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by positivity)
  have hp : Tendsto (sourceHeatPrefactor n) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ≥0 => (2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2)) atTop (𝓝 0)
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (div_pos (by exact_mod_cast hn) (by norm_num) :
        0 < (n : ℝ) / 2)).comp ht
  have hprof : Tendsto (fun t : ℝ≥0 => ∫ x, sourceHeatProfile n t x * f x)
      atTop (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall fun t => (sourceHeatProfile_continuous n t).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (sourceHeatProfile n t x),
          abs_of_pos (sourceHeatProfile_bounds n t x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (sourceHeatProfile_bounds n t x).2
    · exact hf.norm
    · exact Eventually.of_forall fun x => by
        simpa using (sourceHeatProfile_tendsto_one n x).mul_const (f x)
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using hp.mul hprof).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  rw [← sourceHeatLaw_eq_multivariateGaussian]
  simpa using (sourceHeatLaw_setIntegral n t ht univ MeasurableSet.univ f).symm

/-- The normalized restriction on the original observation space pushes
forward to the normalized restriction of its Gaussian law. -/
theorem heat_observation_conditioned_law {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → EuclideanSpace ℝ (Fin n)) (hZ : Measurable Z) (t : ℝ≥0)
    (hlaw : HasLaw Z (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hI : MeasurableSet I) :
    (P[|Z ⁻¹' I]).map Z = sourceHeatConditionalLaw n t I := by
  have hmap := hlaw.map_eq.trans (sourceHeatLaw_eq_multivariateGaussian n t).symm
  rw [ProbabilityTheory.cond, sourceHeatConditionalLaw, Measure.map_smul _ hZ.aemeasurable.restrict,
    ← Measure.restrict_map hZ hI, ← Measure.map_apply hZ hI, hmap]

/-- For a bounded Borel set of positive volume the probability of the
observation lying in it vanishes, while its actual conditional laws
converge weakly to normalized Lebesgue measure there. -/
theorem heat_observation_dispersion_and_conditional_uniformity {n : ℕ} (hn : 0 < n)
    {Ω : ℝ≥0 → Type*} [∀ t, MeasurableSpace (Ω t)] (P : (t : ℝ≥0) → Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (Z : (t : ℝ≥0) → Ω t → EuclideanSpace ℝ (Fin n))
    (hZ : ∀ t, Measurable (Z t))
    (hlaw : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t))
    (I : Set (EuclideanSpace ℝ (Fin n))) (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0) :
    let Q := fun t : ℝ≥0 => ((P t)[|(Z t) ⁻¹' I]).map (Z t)
    (∀ t > 0, 0 < (P t ((Z t) ⁻¹' I)).toReal) ∧
    Tendsto (fun t => (P t ((Z t) ⁻¹' I)).toReal) atTop (𝓝 0) ∧
    ∃ (ν : Ioi (0 : ℝ≥0) → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
      (U : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      (∀ t : Ioi (0 : ℝ≥0), ↑(ν t) = Q t) ∧ (U : Measure _) = (volume I)⁻¹ • volume.restrict I ∧
        Tendsto ν atTop (𝓝 U) := by
  dsimp only
  have hmass (t : ℝ≥0) : P t ((Z t) ⁻¹' I) = sourceHeatLaw n t I := by
    rw [← Measure.map_apply (hZ t) hI, (hlaw t).map_eq, sourceHeatLaw_eq_multivariateGaussian]
  simp_rw [hmass]
  refine ⟨fun t ht => sourceHeatLaw_setMass_pos n t ht I hI hb hpos,
    sourceHeatLaw_longTime_mass n hn I hI hb, ?_⟩
  let ν (t : Ioi (0 : ℝ≥0)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨sourceHeatConditionalLaw n t I, sourceHeatConditionalLaw_probability n t t.property I hI hb hpos⟩
  let U : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨sourceHeatUniformLaw n I, sourceHeatUniformLaw_probability n I hb hpos⟩
  refine ⟨ν, U, fun t => (heat_observation_conditioned_law (P t) (Z t) (hZ t) t (hlaw t) I hI).symm,
    rfl, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hcoe : Tendsto ((↑) : Ioi (0 : ℝ≥0) → ℝ≥0) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (⟨b + 1, by change 0 < b + 1; positivity⟩ : Ioi (0 : ℝ≥0))] with t ht
    exact (by simp : b ≤ b + 1).trans ht
  exact (sourceHeatConditionalLaw_tendsto_uniform n I hI hb hpos f f.continuous ‖f‖
    f.norm_coe_le_norm).comp hcoe

end ProSto.Gaussian
