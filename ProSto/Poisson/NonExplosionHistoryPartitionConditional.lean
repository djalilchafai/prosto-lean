import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From finite-history atoms to a conditional expectation identity

Source: `ch-poisson.tex:1519–1525`. This module makes the history partition
and the countable summation over its atoms explicit. If the history fibers
generate the conditioning sigma-algebra, and the finite-history calculation
gives the same integral of `f` and the history-measurable candidate `g` on
each fiber, uniqueness of conditional expectation yields the AE identity.
The generation property includes the universal set, so it forces the fibers to
cover the space. The countable index, disjointness, atom integral identities,
and integrability are inputs; this module does not construct them from the
clock model.
-/

open MeasureTheory

namespace ProSto.Poisson

private noncomputable def selectedHistoryFiber {Ω κ : Type*} [MeasurableSpace Ω]
    (fiber : κ → Set Ω) (J : Set κ) (i : κ) : Set Ω :=
  by classical exact if i ∈ J then fiber i else ∅

/-- A countable measurable partition whose fibers generate `m`, together with
the finite-history integral identities, determines the conditional
expectation. The countable sums over all selected fibers are proved using
`integral_iUnion`; countability and the partition/generation facts are
explicit hypotheses rather than hidden consequences of a path model. -/
theorem condExp_eq_of_countable_history_partition
    {Ω κ : Type*} (m₀ m : MeasurableSpace Ω) (μ : @Measure Ω m₀)
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] [Countable κ]
    (fiber : κ → Set Ω)
    (hFiberMeas : ∀ i, MeasurableSet[m] (fiber i))
    (hDisjoint : Pairwise (Function.onFun Disjoint fiber))
    (hGeneration : ∀ s, MeasurableSet[m] s →
      ∃ J : Set κ, s = ⋃ i, selectedHistoryFiber fiber J i)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hAtomIntegral : ∀ i, ∫ x in fiber i, f x ∂μ =
      ∫ x in fiber i, g x ∂μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    μ[f | m] =ᵐ[μ] g := by
  classical
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun s hs hfinite => hg.integrableOn)
    (fun s hs hfinite => ?_) hgm).symm
  obtain ⟨J, hJ⟩ := hGeneration s hs
  let F : κ → Set Ω := selectedHistoryFiber fiber J
  have hFMeas (i : κ) : MeasurableSet[m₀] (F i) := by
    by_cases hi : i ∈ J
    · have hEq : F i = fiber i := by simp [F, selectedHistoryFiber, hi]
      rw [hEq]
      exact hm (fiber i) (hFiberMeas i)
    · simp [F, selectedHistoryFiber, hi]
  have hFDisjoint : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    change Disjoint (selectedHistoryFiber fiber J i) (selectedHistoryFiber fiber J j)
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · simpa [selectedHistoryFiber, hi, hj] using hDisjoint hij
    · simp [selectedHistoryFiber, hi, hj]
    · simp [selectedHistoryFiber, hi, hj]
    · simp [selectedHistoryFiber, hi, hj]
  have hIntegrableUnion (u : Ω → ℝ) (hu : Integrable u μ) :
      IntegrableOn u (⋃ i, F i) μ := hu.integrableOn
  have hSumEq : (∑' i, ∫ x in F i, f x ∂μ) =
      ∑' i, ∫ x in F i, g x ∂μ := by
    apply tsum_congr
    intro i
    by_cases hi : i ∈ J
    · simpa [F, selectedHistoryFiber, hi] using hAtomIntegral i
    · simp [F, selectedHistoryFiber, hi]
  calc
    ∫ x in s, g x ∂μ = ∫ x in (⋃ i, F i), g x ∂μ := by rw [hJ]
    _ = ∑' i, ∫ x in F i, g x ∂μ :=
      integral_iUnion hFMeas hFDisjoint (hIntegrableUnion g hg)
    _ = ∑' i, ∫ x in F i, f x ∂μ := hSumEq.symm
    _ = ∫ x in (⋃ i, F i), f x ∂μ :=
      (integral_iUnion hFMeas hFDisjoint (hIntegrableUnion f hf)).symm
    _ = ∫ x in s, f x ∂μ := by rw [← hJ]

end ProSto.Poisson
