import ProSto.Basics.SlutskyJointCharacteristic
import ProSto.Basics.SlutskyConstantLimitInProbability
import ProSto.Basics.SlutskyExponentialUniformContinuity
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy closure of the source's Slutsky characteristic-function proof

Source: `ch-rappels.tex:580–617`. Lines 599–617 establish convergence of the
joint characteristic functions by the near/far split and the constant
coordinate limit. This module applies Mathlib's finite-dimensional Lévy
theorem to the joint laws. The appeal to Lévy is implicit in the course's
short proof and is made explicit here; the source's split is retained as the
characteristic-function input. No alternative proof of Slutsky is used.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ProSto.Basics

local notation "JointSpace" => WithLp 2 (ℝ × ℝ)

/-- Slutsky's lemma, closed from the characteristic-function estimate in the
preceding module by Lévy's convergence theorem on the two-dimensional
Euclidean product space. The joint laws are pushed forward along the pair map
and represented in `WithLp 2 (ℝ × ℝ)` for Mathlib's Hilbert-space API. The
convergence-in-probability thresholds are derived by the cutoff argument from
the law convergence of `Yₙ` to the constant `y`, and the uniform-continuity
modulus is derived from uniform continuity of the complex exponential on a
left half-plane. Thus neither is an extra assumption of the source-facing
theorem. -/
theorem slutsky_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn Y : ℕ → Ω → ℝ) (X : Ω → ℝ) (y : ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hYn : ∀ n, Measurable (Y n))
    (hX : Measurable X)
    (hLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (X ω) ∂μ)))
    (hYLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (f y))) :
    TendstoInDistribution
      (fun n ω => (Xn n ω, Y n ω)) atTop
      (fun ω => (X ω, y))
      (fun _ : ℕ => μ) μ := by
  let Z : ℕ → Ω → JointSpace := fun n ω => WithLp.toLp 2 (Xn n ω, Y n ω)
  let ZLimit : Ω → JointSpace := fun ω => WithLp.toLp 2 (X ω, y)
  let pairMap : ℕ → Ω → ℝ × ℝ := fun n ω => (Xn n ω, Y n ω)
  let jointLaw : ℕ → Measure (ℝ × ℝ) := fun n => μ.map (pairMap n)
  let vectorLaw : ℕ → Measure JointSpace := fun n =>
    Measure.map (WithLp.toLp 2) (jointLaw n)
  have hVectorLaw (n : ℕ) : vectorLaw n = μ.map (Z n) := by
    change Measure.map (WithLp.toLp 2) (μ.map (pairMap n)) = _
    rw [Measure.map_map
      (WithLp.measurable_toLp 2 (ℝ × ℝ)) ((hXn n).prodMk (hYn n))]
    rfl
  let limitPairLaw : Measure (ℝ × ℝ) := μ.map (fun ω => (X ω, y))
  let limitVectorLaw : Measure JointSpace :=
    Measure.map (WithLp.toLp 2) limitPairLaw
  have hLimitVectorLaw : limitVectorLaw = μ.map ZLimit := by
    change Measure.map (WithLp.toLp 2) (μ.map (fun ω => (X ω, y))) = _
    rw [Measure.map_map
      (WithLp.measurable_toLp 2 (ℝ × ℝ)) (hX.prodMk measurable_const)]
    rfl
  have hZmeas (n : ℕ) : Measurable (Z n) :=
    (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp ((hXn n).prodMk (hYn n))
  have hZLimitMeas : Measurable ZLimit :=
    (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp (hX.prodMk measurable_const)
  have hYprob := convergenceInLaw_const_implies_tendstoInMeasure
    μ Y y hYn hYLaw
  have hUniform : ∀ s ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ u v : ℝ, |u - v| < η →
        ‖Complex.exp ((s * u : ℝ) * Complex.I) -
          Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤ ε := by
    intro s ε hε
    exact characteristic_exponential_uniform_modulus s ε hε
  have hChar (v : JointSpace) :
      Tendsto (fun n => charFun (vectorLaw n) v) atTop
        (𝓝 (charFun limitVectorLaw v)) := by
    let p := WithLp.ofLp v
    have hInner (n : ℕ) (ω : Ω) :
        inner ℝ (Z n ω) v = p.1 * Xn n ω + p.2 * Y n ω := by
      simp [Z, p]
    have hInnerLimit (ω : Ω) :
        inner ℝ (ZLimit ω) v = p.1 * X ω + p.2 * y := by
      simp [ZLimit, p]
    have hMapChar (n : ℕ) : charFun (vectorLaw n) v =
        ∫ ω, Complex.exp
          ((p.1 * Xn n ω + p.2 * Y n ω : ℝ) * Complex.I) ∂μ := by
      rw [hVectorLaw n, charFun_eq_integral_innerProbChar]
      rw [integral_map (hZmeas n).aemeasurable
        ((BoundedContinuousFunction.innerProbChar v).continuous.measurable.aestronglyMeasurable)]
      apply integral_congr_ae
      filter_upwards with ω
      rw [BoundedContinuousFunction.innerProbChar_apply, hInner]
    have hMapCharLimit : charFun limitVectorLaw v =
        ∫ ω, Complex.exp
          ((p.1 * X ω + p.2 * y : ℝ) * Complex.I) ∂μ := by
      rw [hLimitVectorLaw, charFun_eq_integral_innerProbChar]
      rw [integral_map hZLimitMeas.aemeasurable
        ((BoundedContinuousFunction.innerProbChar v).continuous.measurable.aestronglyMeasurable)]
      apply integral_congr_ae
      filter_upwards with ω
      rw [BoundedContinuousFunction.innerProbChar_apply, hInnerLimit]
    have hJointChar := joint_characteristic_integral_tendsto_of_slutsky_inputs
      μ Xn Y X y hXn hYn hX hLaw hYprob hUniform p.1 p.2
    simpa only [hMapChar, hMapCharLimit] using hJointChar
  have hZae (n : ℕ) : AEMeasurable (Z n) μ := (hZmeas n).aemeasurable
  have hZLimitAe : AEMeasurable ZLimit μ := hZLimitMeas.aemeasurable
  have hHilbert : TendstoInDistribution Z atTop ZLimit
      (fun _ : ℕ => μ) μ :=
    TendstoInDistribution.of_tendsto_charFun
      (fun n => hZae n) hZLimitAe
      (by simpa only [hVectorLaw, hLimitVectorLaw] using hChar)
  have hOfLpCont : Continuous (WithLp.ofLp : JointSpace → ℝ × ℝ) :=
    WithLp.prod_continuous_ofLp 2 ℝ ℝ
  convert hHilbert.continuous_comp hOfLpCont using 1
  · funext n ω
    change (Xn n ω, Y n ω) = WithLp.ofLp (WithLp.toLp 2 (Xn n ω, Y n ω))
    exact WithLp.ofLp_toLp 2 _
  · funext ω
    change (X ω, y) = WithLp.ofLp (WithLp.toLp 2 (X ω, y))
    exact WithLp.ofLp_toLp 2 _

end ProSto.Basics
