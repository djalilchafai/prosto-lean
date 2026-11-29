import ProSto.Brownian.EnglishBrownianConditionalHeatCompanion
import ProSto.Gaussian.GaussianIsotropicCanonicalProduct
import ProSto.Gaussian.SourceHeatDensityEquation
import ProSto.Gaussian.SourceHeatCanonicalSmallTime

/-! Brownian marginal laws, their deterministic linear heat evolution, and
the positive-time propagation of heat, in `ch-gaussiennes.tex` lines 485–492
and 504–507. -/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal Laplacian Topology
noncomputable section
namespace ProSto.Gaussian

/-- On its original space the Brownian marginal at time t is obtained by
convolving its initial law with N(0,tI), including t=0. -/
theorem french_brownian_heat_evolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
    (hB : IsFrenchSourceBrownian n P B) (t : ℝ≥0) :
    let X := fun t ω => WithLp.toLp 2 (B t ω)
    HasLaw (X t) ((P.map (X 0)) ∗ multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let X := fun t => e ∘ B t
  let Y := e ∘ (fun ω => B t ω - B 0 ω)
  have hY : HasLaw Y (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
    rw [gaussianIsotropic_canonical_product]
    have h := hB.increment_law 0 t bot_le
    rw [tsub_zero] at h
    exact (show HasLaw e (maxwellGaussianProductEuclidean n t) (sourceBrownianGaussian n t) from
      ⟨e.measurable.aemeasurable, rfl⟩).comp h
  have hX : HasLaw (X 0) (P.map (X 0)) P := ⟨(e.measurable.comp (hB.measurable 0)).aemeasurable, rfl⟩
  have hI : IndepFun (X 0) Y P := (hB.initial_increment_independent t).comp e.measurable e.measurable
  apply (hI.hasLaw_add hX hY).congr
  exact .of_forall fun ω => by
    change WithLp.toLp 2 (B t ω) = WithLp.toLp 2 (B 0 ω + (B t ω - B 0 ω))
    rw [add_sub_cancel]

/-- Linearity of the heat law evolution on finite initial measures, expressed
by the action on arbitrary nonnegative finite linear combinations. -/
theorem brownian_heat_evolution_linear {n : ℕ} (t : ℝ≥0)
    (ν ξ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (a b : ℝ≥0) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    ((a : ℝ≥0∞) • ν + (b : ℝ≥0∞) • ξ) ∗ μ =
      (a : ℝ≥0∞) • (ν ∗ μ) + (b : ℝ≥0∞) • (ξ ∗ μ) := by
  dsimp only
  rw [Measure.add_conv, Measure.conv_smul_left, Measure.conv_smul_left]

/-- With zero initial state the marginal starts at δ₀, and its positive-time
density is the fundamental heat kernel satisfying the genuine heat equation.
Its strictly positive values give positive mass to every nonempty open set. -/
theorem french_brownian_zero_start_heat_kernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
    (hB : IsFrenchSourceBrownian n P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => WithLp.toLp 2 (B t ω)
    let μ := fun t : ℝ≥0 => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (∀ t, HasLaw (X t) (μ t) P) ∧ μ 0 = Measure.dirac 0 ∧
    Filter.Tendsto (fun t => (μ t).toProbabilityMeasure) (𝓝 0)
      (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).toProbabilityMeasure) ∧
    (∀ (t : ℝ≥0), 0 < t → P.map (X t) = volume.withDensity
      (fun x => ENNReal.ofReal (sourceHeatKernel n t x))) ∧
    (∀ (t : ℝ≥0), 0 < t → ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
      0 < P ((X t) ⁻¹' U)) ∧
    (∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      0 < sourceHeatKernel n t x ∧ HasDerivAt (fun s => sourceHeatKernel n s x)
        ((1/2 : ℝ) * (Δ (sourceHeatKernel n t)) x) t) := by
  let X := fun t ω => WithLp.toLp 2 (B t ω)
  have hz : P.map (X 0) = Measure.dirac 0 := by
    have he : X 0 =ᵐ[P] fun _ => 0 := h0.mono fun ω hω => by simp [X, hω]
    rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
  have hl (t : ℝ≥0) := french_brownian_heat_evolution hB t
  change ∀ t : ℝ≥0, HasLaw (X t) (P.map (X 0) ∗ _) P at hl
  simp only [hz, Measure.dirac_zero_conv] at hl
  have hp (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) : 0 < sourceHeatKernel n t x := by
    unfold sourceHeatKernel
    positivity
  have hd (t : ℝ≥0) (ht : 0 < t) : P.map (X t) =
      volume.withDensity (fun x => ENNReal.ofReal (sourceHeatKernel n t x)) :=
    (hl t).map_eq.trans (canonical_heat_kernel_density n t ht)
  refine ⟨hl, (canonical_heat_law_small_time n).1, (canonical_heat_law_small_time n).2,
    hd, ?_, fun t ht x => ⟨hp t ht x, canonical_heat_kernel_heat_equation n t ht x⟩⟩
  intro t ht U ho hU
  change 0 < P ((X t) ⁻¹' U)
  rw [← Measure.map_apply_of_aemeasurable (hl t).aemeasurable ho.measurableSet, hd t ht]
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hm : Measurable (fun x => ENNReal.ofReal (sourceHeatKernel n t x)) := by
    unfold sourceHeatKernel
    fun_prop
  exact (ho.measure_pos volume hU).ne' (withDensity_absolutelyContinuous' hm.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp t ht x)).ne') hzero)

/-- The instantaneous rate of change at a spatial point has the sign of
the spatial Laplacian, including the zero rate at a harmonic point. -/
theorem heat_kernel_rate_sign {n : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    let rate := deriv (fun s => sourceHeatKernel n s x) t
    let curvature := (Δ (sourceHeatKernel n t)) x
    (0 < rate ↔ 0 < curvature) ∧ (rate = 0 ↔ curvature = 0) ∧ (rate < 0 ↔ curvature < 0) := by
  dsimp only
  rw [(canonical_heat_kernel_heat_equation n t ht x).deriv]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩

end ProSto.Gaussian
