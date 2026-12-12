import ProSto.Basics.MeasurableMeanValueSelector
import ProSto.Basics.DeltaContinuousDerivativeInProbability
import ProSto.Basics.SlutskyLevyClosure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# First-order delta method: source-ordered assembly

Source: `ch-rappels.tex`, theorem `delta` and proof, lines 627–655. The
statement below assembles the first-order proof: scaled convergence in law,
the preliminary Slutsky step giving `Xₙ-bₙ → 0` in probability, the minimal
measurable mean-value point, continuity of `f′`, and the final Slutsky product.
The existence and least-point properties of the selector are imported from
`MeasurableMeanValueSelector`; the final Slutsky product uses Mathlib's
`TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`,
whose interface matches the probability-convergence input produced by the
source proof. `SlutskyLevyClosure` is imported as the characteristic-function
closure already formalized for the preceding source chapter; its current
test-function interface is not needed for this direct source-ordered use.

The higher-order Taylor assertion in the same theorem is not included.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace ProSto.Basics

/-- A real-valued weak convergence statement in the test-function interface
used in the notes follows from Mathlib's law convergence object. -/
private theorem tendsto_testIntegrals_of_distribution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hW : ∀ n, AEMeasurable (W n) μ) (hZ : AEMeasurable Z μ)
    (hLaw : TendstoInDistribution W atTop Z (fun _ : ℕ => μ) μ) :
    ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (W n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
  intro f hf ⟨B, hB⟩
  have hBnonneg : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f, hf⟩ (2 * B) (by
      intro x y
      calc
        |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ B + B := add_le_add (hB x) (hB y)
        _ = 2 * B := by ring)
  have hWeak :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hLaw.tendsto φ
  have hMap (n : ℕ) :
      (∫ z, φ z ∂μ.map (W n)) = ∫ ω, f (W n ω) ∂μ := by
    rw [integral_map (hW n) (φ.continuous.aestronglyMeasurable)]
    rfl
  have hMapLimit :
      (∫ z, φ z ∂μ.map Z) = ∫ ω, f (Z ω) ∂μ := by
    rw [integral_map hZ (φ.continuous.aestronglyMeasurable)]
    rfl
  have hWeak' : Tendsto (fun n => ∫ ω, f (W n ω) ∂μ) atTop
      (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
    change Tendsto (fun n => ∫ z, φ z ∂μ.map (W n)) atTop
      (𝓝 (∫ z, φ z ∂μ.map Z)) at hWeak
    have hWeakSeq := hWeak.congr' (Filter.Eventually.of_forall hMap)
    simpa only [hMapLimit] using hWeakSeq
  exact hWeak'

/-- Distributional convergence to a constant gives convergence in probability,
using the source's continuous cutoff test. -/
theorem distribution_to_constant_inMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Ω → ℝ) (hWmeas : ∀ n, Measurable (W n)) :
    (hLaw : TendstoInDistribution W atTop (fun _ : Ω => (0 : ℝ))
      (fun _ : ℕ => μ) μ) →
    TendstoInMeasure μ W atTop (fun _ : Ω => (0 : ℝ)) := by
  intro hLaw
  have hTest := tendsto_testIntegrals_of_distribution μ W
    (fun _ => 0) (fun n => (hWmeas n).aemeasurable)
    (measurable_const.aemeasurable) hLaw
  have hTestConst : ∀ f : ℝ → ℝ, Continuous f →
      (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Tendsto (fun n => ∫ ω, f (W n ω) ∂μ) atTop (𝓝 (f 0)) := by
    intro g hg hbound
    simpa using hTest g hg hbound
  have hProbReal := convergenceInLaw_const_implies_tendstoInMeasure
    μ W 0 hWmeas hTestConst
  have hProbReal' : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {ω | ε ≤ |W n ω - 0|}) atTop (𝓝 0) := by
    simpa [integral_const, Real.dist_eq] using hProbReal
  exact (tendstoInMeasure_iff_measureReal_dist).2 (by
    simpa [Real.dist_eq] using hProbReal')

/-- First-order delta method in the source's proof order. The scaled variables
`aₙ(Xₙ-bₙ)` converge in law to `Z`; `aₙ→∞` gives the preliminary
`Xₙ-bₙ→0` in probability through Slutsky with `1/aₙ`. The source's least
mean-value selector then yields `f′(Yₙ)→f′(b)` in probability, and the final
Slutsky product gives the claimed limit. -/
theorem deltaMethod_firstOrder
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hfcont : Continuous f)
    (hderiv : Continuous (deriv f))
    (a bseq : ℕ → ℝ) (b : ℝ) (Xn : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (ha : Tendsto a atTop atTop) (hb : Tendsto bseq atTop (𝓝 b))
    (hXmeas : ∀ n, Measurable (Xn n)) (hZmeas : Measurable Z)
    (hScaledLaw : TendstoInDistribution
      (fun n ω => a n * (Xn n ω - bseq n)) atTop Z (fun _ : ℕ => μ) μ) :
    TendstoInDistribution
      (fun n ω => a n * (f (Xn n ω) - f (bseq n))) atTop
      (fun ω => deriv f b * Z ω) (fun _ : ℕ => μ) μ := by
  let U : ℕ → Ω → ℝ := fun n ω => a n * (Xn n ω - bseq n)
  let c : ℕ → ℝ := fun n => (a n)⁻¹
  let W : ℕ → Ω → ℝ := fun n ω => U n ω * c n
  have hc : Tendsto c atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  have hcInMeasure : TendstoInMeasure μ (fun (n : ℕ) (_ω : Ω) => c n) atTop
      (fun _ => (0 : ℝ)) := by
    apply (tendstoInMeasure_iff_dist).2
    intro ε hε
    have hclose : ∀ᶠ n : ℕ in atTop, dist (c n) 0 < ε :=
      hc (Metric.ball_mem_nhds 0 hε)
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hclose
    refine ⟨N, ?_⟩
    intro n hn
    have hdist : dist (c n) 0 < ε := hN n hn
    have hEmpty : {ω : Ω | ε ≤ dist (c n) 0} = ∅ := by
      ext ω
      have hlt : |c n| < ε := by simpa [Real.dist_eq] using hdist
      simp [not_le_of_gt hlt]
    calc
      μ {ω | ε ≤ dist (c n) 0} = 0 := by rw [hEmpty, measure_empty]
      _ ≤ δ := bot_le
  have hUmeas : ∀ n, Measurable (U n) := by
    intro n
    exact ((hXmeas n).sub measurable_const).const_mul (a n)
  have hCLaw : ∀ g : ℝ → ℝ, Continuous g →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ ω, g (c n) ∂μ) atTop (𝓝 (g 0)) := by
    intro g hg _
    have hpoint := hg.continuousAt.tendsto.comp hc
    simpa [Function.comp_def, integral_const] using hpoint
  have hULaw := tendsto_testIntegrals_of_distribution μ U Z
    (fun n => (hUmeas n).aemeasurable) hScaledLaw.aemeasurable_limit hScaledLaw
  have hPair := slutsky_tendstoInDistribution μ U
    (fun (n : ℕ) (_ω : Ω) => c n) Z 0 hUmeas
    (fun _ => measurable_const) hZmeas hULaw hCLaw
  have hWlaw : TendstoInDistribution W atTop (fun _ => (0 : ℝ))
      (fun _ : ℕ => μ) μ := by
    have hmul : Continuous (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
    have h := hPair.continuous_comp hmul
    apply h.congr
    · intro n
      apply ae_of_all
      intro ω
      rfl
    · exact ae_of_all μ fun ω => by simp
  have hWmeas : ∀ n, Measurable (W n) := by
    intro n
    dsimp [W, U]
    fun_prop
  have hWprob : TendstoInMeasure μ W atTop (fun _ => (0 : ℝ)) :=
    distribution_to_constant_inMeasure μ W hWmeas hWlaw
  have haPositive : ∀ᶠ n : ℕ in atTop, a n ≠ 0 := by
    filter_upwards [ha.eventually_gt_atTop 1] with n hn
    exact ne_of_gt (by linarith)
  have hDeviation : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (Xn n ω) (bseq n)}) atTop (𝓝 0) := by
    intro ε hε
    have hWε := (tendstoInMeasure_iff_dist.mp hWprob) ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp hWε δ hδ
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 haPositive
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn₂ := hN₂ n (le_trans (le_max_right _ _) hn)
    have hEq : ∀ ω, W n ω = Xn n ω - bseq n := by
      intro ω
      change a n * (Xn n ω - bseq n) * (a n)⁻¹ = Xn n ω - bseq n
      rw [mul_right_comm, mul_inv_cancel₀ hn₂, one_mul]
    have hEvents : {ω | ε ≤ dist (Xn n ω) (bseq n)} =
        {ω | ε ≤ dist (W n ω) 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hEq ω]
      simp [Real.dist_eq]
    rw [hEvents]
    exact hn₁
  let Y : ℕ → Ω → ℝ := fun n ω =>
    minimalMeanValuePoint f (Xn n ω) (bseq n)
  have hYmeas : ∀ n, Measurable (Y n) := by
    intro n
    have hsel := measurable_minimalMeanValuePoint f hf hfcont hderiv
    show Measurable (fun ω => minimalMeanValuePoint f (Xn n ω) (bseq n))
    exact Measurable.comp (g := fun p : ℝ × ℝ => minimalMeanValuePoint f p.1 p.2)
      (f := fun ω => (Xn n ω, bseq n)) hsel ((hXmeas n).prodMk measurable_const)
  have hbetween : ∀ n ω,
      min (Xn n ω) (bseq n) ≤ Y n ω ∧
        Y n ω ≤ max (Xn n ω) (bseq n) := by
    intro n ω
    have hs := minimalMeanValuePoint_spec f hf hderiv (Xn n ω) (bseq n)
    exact ⟨by simpa [Y] using hs.1, by simpa [Y] using hs.2.1⟩
  have hYprob := intermediate_point_tendstoInMeasure μ Xn Y bseq b
    hbetween hDeviation hb
  have hDerivativeProb := continuousAt_map_tendstoInMeasure μ Y hYmeas b
    (deriv f) hderiv.measurable hderiv.continuousAt hYprob
  let V : ℕ → Ω → ℝ := fun n ω => deriv f (Y n ω)
  have hVmeas : ∀ n, Measurable (V n) := by
    intro n
    exact hderiv.measurable.comp (hYmeas n)
  have hVInMeasure : TendstoInMeasure μ V atTop (fun _ => deriv f b) := by
    apply (tendstoInMeasure_iff_dist).2
    simpa [V, Real.dist_eq] using hDerivativeProb
  have hFinal := hScaledLaw.continuous_comp_prodMk_of_tendstoInMeasure_const
    (X := U) (Y := V) (Z := Z) (c := deriv f b)
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
    hVInMeasure (fun n => (hVmeas n).aemeasurable)
  have hMVT (n : ℕ) (ω : Ω) :
      f (Xn n ω) - f (bseq n) =
        deriv f (Y n ω) * (Xn n ω - bseq n) := by
    simpa [Y] using (minimalMeanValuePoint_spec f hf hderiv
      (Xn n ω) (bseq n)).2.2
  apply hFinal.congr
  · intro n
    apply ae_of_all
    intro ω
    calc
      a n * (Xn n ω - bseq n) * deriv f (Y n ω) =
          a n * (deriv f (Y n ω) * (Xn n ω - bseq n)) := by ring
      _ = a n * (f (Xn n ω) - f (bseq n)) := by rw [hMVT n ω]
  · exact ae_of_all μ fun ω => by simp; ring

end ProSto.Basics
