import ProSto.Brownian.MBSLLNBrownianMeasurableModification
import ProSto.Brownian.MBSLLNDyadicGridFamily
import ProSto.Brownian.MBSLLNDyadicRationalSup

/-!
# One Brownian path representative on all dyadic grid times

Source link: `ch-brownien.tex:1493–1613` (the Brownian pathwise-continuity
framework used by the later dyadic argument at lines 868–879). For each fixed
block index n, the measurable modification agrees with the original Brownian
coordinate almost surely at each fixed time. Since the union of that block's
finite dyadic grids and its rational block times is countable, this lemma
intersects those events and obtains one event on which both processes agree
at all those times. It makes no continuity claim about the modification.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

theorem brownianMeasurableModification_ae_eq_at_all_dyadic_grid_times
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ m k : ℕ,
      brownianMeasurableModification hB.toIsPreBrownianReal
        (dyadicBlockGridTime n m k) ω =
      B (dyadicBlockGridTime n m k) ω := by
  apply ae_all_iff.2
  intro m
  apply ae_all_iff.2
  intro k
  exact brownianMeasurableModification_ae_eq hB.toIsPreBrownianReal
    (dyadicBlockGridTime n m k)

/-- The same simultaneous agreement for every rational time used in the
countable rational supremum. -/
theorem brownianMeasurableModification_ae_eq_at_all_rational_block_times
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ q : ℚ,
      brownianMeasurableModification hB.toIsPreBrownianReal
        (dyadicRationalBlockTime n q) ω =
      B (dyadicRationalBlockTime n q) ω := by
  apply ae_all_iff.2
  intro q
  exact brownianMeasurableModification_ae_eq hB.toIsPreBrownianReal
    (dyadicRationalBlockTime n q)

end ProSto.Brownian
