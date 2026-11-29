import ProSto.Martingales.L2MartingaleHilbertBridge

/-!
# From the course's moment bound to the Hilbert-space convergence input

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1636–1643. The course
assumes `sup_n E(M_n²) < ∞`, obtains summable increment energies from the tail
variance identity, and invokes completeness of `L²`. This module connects the
real integral bound to the norms of the existing `Lp ℝ 2 μ` representatives
and assembles the already formalized variance and completeness steps.
-/

open MeasureTheory
open Filter
open scoped BigOperators MeasureTheory ProbabilityTheory Topology

namespace ProSto.Martingales

/-- The squared norm of the `L²` class is the second moment of its chosen
representative. -/
theorem martingaleL2Class_norm_sq_eq_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ‖martingaleL2Class M hL2 n‖ ^ 2 =
      ∫ ω, M n ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [martingaleL2Class, L2.inner_def, RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards [(hL2 n).coeFn_toLp] with ω hω
  rw [hω]
  ring

/-- The source's uniform second-moment assumption supplies the Hilbert-space
uniform norm bound needed by the convergence assembly. -/
theorem martingaleL2Class_uniform_norm_sq_of_uniform_second_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (C : ℝ)
    (hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C) :
    ∀ n, ‖martingaleL2Class M hL2 n‖ ^ 2 ≤ C := by
  intro n
  rw [martingaleL2Class_norm_sq_eq_integral_sq]
  exact hMoment n

/-- Full source chain through convergence in `L²`, under the explicit
square-integrability, martingale, and uniform second-moment hypotheses. The
tail-variance identity is derived from the conditional-expectation
orthogonality module, and summability is supplied by the source's Hilbert-space
assembly lemma. -/
theorem exists_l2_limit_of_uniform_second_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (C : ℝ) (hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C) :
    ∃ Mlim : Lp ℝ 2 μ,
      Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim) := by
  exact exists_limit_of_uniform_secondMoment_and_tailVariance
    (martingaleL2Class M hL2) C
    (martingaleL2Class_uniform_norm_sq_of_uniform_second_moment M hL2 C hMoment)
    (martingaleL2_tailVariance ℱ M hM hL2)

end ProSto.Martingales
