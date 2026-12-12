import ProSto.Poisson.PpsWeakMarkovFixedPrefixResidualLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Mixing the fixed-prefix residual laws

Source: `ch-poisson.tex:559–571`. The text first fixes the finite prefix and
shows that the conditional law of every finite residual future vector is the
same exponential product law, independent of the prefix values. This module
formalizes the measure-theoretic mixing step: any law of prefixes, when
combined with those pointwise constant residual kernels, gives a product joint
law, hence independence from the prefix.

The identification of this bind law with the actual conditional law given
`N_s=m` under a full Poisson process, and extension from finite prefixes to
the natural filtration, remain separate source-level obligations.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Poisson

/-- Conditional law of a finite post-observation wait vector after fixing a
prefix. Prefixes whose arrival time exceeds `s` cannot occur with `N_s=m`; a
fresh product law is assigned there so the kernel is total. -/
noncomputable def ppsFixedPrefixFutureKernel
    (rate s : ℝ) {m n : ℕ} (pre : Fin m → ℝ) :
    Measure (Fin (n + 1) → ℝ) := by
  classical
  by_cases hTm : ppsFixedPrefixTime pre ≤ s
  · exact (ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi (s - ppsFixedPrefixTime pre)}).map
      (ppsShiftResidualVector (n := n) (s - ppsFixedPrefixTime pre))
  · exact Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)

/-- For every feasible fixed prefix, the source memorylessness calculation
makes the residual-future kernel exactly the iid exponential product law. -/
theorem ppsFixedPrefixFutureKernel_eq_expProduct
    (rate s : ℝ) {m n : ℕ} (pre : Fin m → ℝ) (hrate : 0 < rate) :
    ppsFixedPrefixFutureKernel rate s pre =
      Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate) := by
  classical
  unfold ppsFixedPrefixFutureKernel
  split_ifs with hTm
  · exact pps_conditional_future_vector_law_given_fixed_prefix
      rate s pre hrate hTm n
  · rfl

/-- Mixing the source's fixed-prefix residual kernels over any prefix law
gives the product of that prefix law and the iid future-vector law. -/
theorem pps_fixedPrefixResidualKernel_mixture_eq_prod
    (rate s : ℝ) {m n : ℕ} (hrate : 0 < rate)
    (μpre : Measure (Fin m → ℝ)) :
    μpre.bind (fun pre =>
      (Measure.map (Prod.mk pre) (ppsFixedPrefixFutureKernel rate s pre))) =
      μpre.prod (Measure.pi
        (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) := by
  have hkernel (pre : Fin m → ℝ) :
      Measure.map (Prod.mk pre) (ppsFixedPrefixFutureKernel rate s pre) =
        Measure.map (Prod.mk pre)
          (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) := by
    rw [ppsFixedPrefixFutureKernel_eq_expProduct rate s pre hrate]
  calc
    μpre.bind (fun pre =>
        Measure.map (Prod.mk pre) (ppsFixedPrefixFutureKernel rate s pre)) =
      μpre.bind (fun pre =>
        Measure.map (Prod.mk pre)
          (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))) :=
      Measure.bind_congr_right (Filter.Eventually.of_forall hkernel)
    _ = μpre.prod (Measure.pi
        (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) := by
      have := ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
      rw [Measure.prod_eq_of_sfinite]

/-- The mixed law factors on every measurable rectangle, the defining
independence statement for the finite prefix and future wait vector. -/
theorem pps_fixedPrefixResidualKernel_mixture_independent
    (rate s : ℝ) {m n : ℕ} (hrate : 0 < rate)
    (μpre : Measure (Fin m → ℝ))
    (A : Set (Fin m → ℝ)) (D : Set (Fin (n + 1) → ℝ)) :
    (μpre.bind (fun pre =>
      Measure.map (Prod.mk pre) (ppsFixedPrefixFutureKernel rate s pre)))
      (A ×ˢ D) =
        μpre A *
          (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) D := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  let : IsProbabilityMeasure
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) := inferInstance
  rw [pps_fixedPrefixResidualKernel_mixture_eq_prod rate s hrate μpre]
  exact Measure.prod_prod A D

end ProSto.Poisson
