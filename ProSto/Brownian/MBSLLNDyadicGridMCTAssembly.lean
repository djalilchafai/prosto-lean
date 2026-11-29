import ProSto.Brownian.MBSLLNDyadicGridMomentEstimate
import ProSto.Brownian.MBSLLNDyadicGridSupSequence
import ProSto.Brownian.MBSLLNDyadicGridSupIdentification
import ProSto.Brownian.MBSLLNDyadicSupPathControl

/-!
# Monotone convergence from the finite dyadic Doob bounds

Source: `ch-brownien.tex:868–879`. The finite-grid estimate, grid
monotonicity, and measurability are derived here from their preceding lemmas.
The explicit dyadic/rational supremum identification is proved in
`MBSLLNDyadicGridSupIdentification.lean` from the source's dyadic density,
Brownian continuity, and modification identities. This module then applies
monotone convergence and gives the rational-time supremum bound. The printed
proof invokes continuous-time Doob directly; the dyadic identity is the
representation bridge used to express the source supremum in the formal
development.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProSto.Brownian

theorem dyadicRationalBlockSup_lintegral_bound_of_grid_identification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ)
    (hGridIdentification : dyadicRationalBlockSup B n =ᵐ[P]
      fun ω => ⨆ m : ℕ, dyadicGridBlockSup hB.toIsPreBrownianReal n m ω) :
    ∫⁻ ω, dyadicRationalBlockSup B n ω ∂P ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n) := by
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    dyadicGridBlockSup hB.toIsPreBrownianReal n m ω
  have hF_meas : ∀ m, AEMeasurable (F m) P := by
    intro m
    exact (measurable_dyadicGridBlockSup hB.toIsPreBrownianReal n m).aemeasurable
  have hF_mono : ∀ᵐ ω ∂P, Monotone (fun m => F m ω) := by
    filter_upwards with ω
    intro i j hij
    exact (dyadicGridBlockSup_monotone hB.toIsPreBrownianReal n hij ω)
  have hF_bound : ∀ m, ∫⁻ ω, F m ω ∂P ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n) := by
    intro m
    exact dyadicGridBlockSup_lintegral_bound hB.toIsPreBrownianReal n m
  calc
    ∫⁻ ω, dyadicRationalBlockSup B n ω ∂P =
        ∫⁻ ω, (⨆ m, F m ω) ∂P := lintegral_congr_ae hGridIdentification
    _ ≤ ENNReal.ofReal (8 / (2 : ℝ) ^ n) :=
      lintegral_iSup_le_of_monotone_grid_bounds F _ hF_meas hF_mono hF_bound

/-- The source's rational-time supremum bound, with the grid identification
discharged by the path-continuity and dyadic-density argument. -/
theorem dyadicRationalBlockSup_lintegral_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    ∫⁻ ω, dyadicRationalBlockSup B n ω ∂P ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n) :=
  dyadicRationalBlockSup_lintegral_bound_of_grid_identification hB n
    (dyadicRationalBlockSup_ae_eq_iSup_grid hB n)

end ProSto.Brownian
