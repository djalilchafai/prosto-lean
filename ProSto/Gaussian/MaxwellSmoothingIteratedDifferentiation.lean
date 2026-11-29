import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import ProSto.Gaussian.MaxwellCurryIntegral

/-!
# Iterating differentiation under a measure

Source: `ch-gaussiennes.tex:427–433`. Mathlib's parametric-integral API proves
one Fréchet derivative at a time. This generic lemma iterates it through all
finite orders. Its inputs explicitly require, at each order, measurable
iterated derivatives and an integrable bound uniform in the spatial variable.
For the Maxwell argument, the remaining task is to supply these derivatives
and bounds for the Gaussian kernel.
-/

open MeasureTheory Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5

namespace ProSto.Gaussian

noncomputable section

variable {E G α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace α] {μ : Measure α}

/-- If the successive multilinear derivative fields of an integrand are
measurable and have integrable spatially uniform bounds at every order, then
their integral is `C∞`. The proof applies the dominated parametric integral
theorem at each stage and identifies the derivative with the integral of the
next field using the continuous multilinear currying equivalence. -/
theorem contDiff_infty_integral_of_iterated_fderiv
    (F : ∀ n, E → α → MaxwellMulti E G n)
    (Fderiv : ∀ n, E → α → E →L[ℝ] MaxwellMulti E G n)
    (bound : ℕ → α → ℝ)
    (hF_meas : ∀ n x, AEStronglyMeasurable (F n x) μ)
    (hF_bound : ∀ n x a, ‖F n x a‖ ≤ bound n a)
    (hbound_int : ∀ n, Integrable (bound n) μ)
    (hFderiv_meas : ∀ n x, AEStronglyMeasurable (Fderiv n x) μ)
    (hFderiv_bound : ∀ n x a, ‖Fderiv n x a‖ ≤ bound (n + 1) a)
    (hF_deriv : ∀ n a x,
      HasFDerivAt (fun z => F n z a) (Fderiv n x a) x)
    (hFderiv_eq_curry : ∀ n x a,
      Fderiv n x a = maxwellCurryLeft E G n (F (n + 1) x a)) :
    ContDiff ℝ ∞ (fun x => ∫ a, F 0 x a ∂μ) := by
  let integralJet : ∀ n, E → MaxwellMulti E G n := fun n x =>
    ∫ a, F n x a ∂μ
  let derivativeJet : ∀ n, E → E →L[ℝ] MaxwellMulti E G n := fun n x =>
    ∫ a, Fderiv n x a ∂μ
  have hF_int : ∀ n x, Integrable (F n x) μ := by
    intro n x
    exact (hbound_int n).mono' (hF_meas n x)
      (Filter.Eventually.of_forall (hF_bound n x))
  have hderiv_integral : ∀ n x,
      HasFDerivAt (integralJet n) (derivativeJet n x) x := by
    intro n x
    have hmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F n z) μ := by
      filter_upwards [] with z
      exact hF_meas n z
    have hbound : ∀ᵐ a ∂μ, ∀ z ∈ Set.univ,
        ‖Fderiv n z a‖ ≤ bound (n + 1) a := by
      filter_upwards [] with a
      intro z hz
      exact hFderiv_bound n z a
    have hdiff : ∀ᵐ a ∂μ, ∀ z ∈ Set.univ,
        HasFDerivAt (F n · a) (Fderiv n z a) z := by
      filter_upwards [] with a
      intro z hz
      exact hF_deriv n a z
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := μ) (s := Set.univ) (x₀ := x)
      (F := fun z a => F n z a) (F' := fun z a => Fderiv n z a)
      (bound := bound (n + 1))
      (univ_mem : Set.univ ∈ 𝓝 x) hmeas (hF_int n x)
      (hFderiv_meas n x) hbound (hbound_int (n + 1)) hdiff
  have hFderiv_int : ∀ n x, Integrable (Fderiv n x) μ := by
    intro n x
    exact (hbound_int (n + 1)).mono' (hFderiv_meas n x)
      (Filter.Eventually.of_forall (hFderiv_bound n x))
  have hderiv_eq_curry : ∀ n x,
      derivativeJet n x = maxwellCurryLeft E G n (integralJet (n + 1) x) := by
    intro n x
    ext v w
    have hEvalInt : Integrable (fun a => Fderiv n x a v) μ :=
      (ContinuousLinearMap.apply ℝ (MaxwellMulti E G n) v).integrable_comp
        (hFderiv_int n x)
    calc
      (derivativeJet n x) v w = ∫ a, Fderiv n x a v w ∂μ := by
        rw [ContinuousLinearMap.integral_apply (hFderiv_int n x) v,
          ContinuousMultilinearMap.integral_apply hEvalInt w]
      _ = ∫ a, F (n + 1) x a (Fin.cons v w) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with a
        rw [hFderiv_eq_curry n x a]
        simp [maxwellCurryLeft, continuousMultilinearCurryLeftEquiv_apply]
      _ = (maxwellCurryLeft E G n (integralJet (n + 1) x)) v w := by
        symm
        exact maxwell_integral_curry_apply (μ := μ) n (F (n + 1) x)
          (hF_int (n + 1) x) v w
  have hcontDiffNat : ∀ (m : ℕ) n, ContDiff ℝ m (integralJet n) := by
    intro m
    induction m with
    | zero =>
        intro n
        have hc : Continuous (integralJet n) := by
          apply continuous_iff_continuousAt.mpr
          intro x
          exact (hderiv_integral n x).differentiableAt.continuousAt
        change ContDiff ℝ 0 (integralJet n)
        exact contDiff_zero.mpr hc
    | succ m ih =>
        intro n
        have hsucc : ContDiff ℝ (m + 1) (integralJet n) := by
          apply contDiff_succ_iff_hasFDerivAt.mpr
          refine ⟨derivativeJet n, ?_, hderiv_integral n⟩
          have heq : derivativeJet n =
              fun x => maxwellCurryLeft E G n (integralJet (n + 1) x) :=
            funext (hderiv_eq_curry n)
          rw [heq]
          exact ContDiff.continuousLinearMap_comp
            (maxwellCurryLeft E G n) (ih (n + 1))
        simpa [Nat.cast_add, Nat.cast_one] using hsucc
  apply contDiff_infty.mpr
  intro n
  exact hcontDiffNat n 0

end

end ProSto.Gaussian
