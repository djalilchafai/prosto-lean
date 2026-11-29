import ProSto.Martingales.ContinuousLocalGridQuadraticSecondMoment
import ProSto.Martingales.ContinuousLocalSecondMomentSeminorm

/-! Uniform L1 integrability of the actual quadratic sums follows from the
derived grid-independent second-moment estimate. No uniform-integrability or
quadratic-variation contract is supplied by callers. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_gridQuadraticFamily_unifIntegrable {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ι → ℕ → ℝ≥0) (ha : ∀ i, Monotone (a i)) (N : ι → ℕ) :
    UnifIntegrable (fun i => continuousLocal_gridQuadraticSum M (a i) (N i)) 1 P := by
  have h2 (i : ι) : MemLp (continuousLocal_gridQuadraticSum M (a i) (N i)) 2 P :=
    continuousLocal_gridQuadraticSum_memLp_two hM K hK hbM (a i) (ha i) (N i)
  apply continuousLocal_unifIntegrable_of_uniform_two P _ (fun i => (h2 i).aestronglyMeasurable)
    (ENNReal.ofReal (10*K^4)^((1 : ℝ)/2)) (by finiteness)
  intro i
  exact continuousLocal_eLpNorm_two_of_square_bound P _ (h2 i) (10*K^4)
    (continuousLocal_gridQuadratic_secondMoment_bound hM K hK hbM (a i) (ha i) (N i))

/-- For a nonnegative actual integrable function, its restricted L1 seminorm
is precisely its restricted first moment in ENNReal form. -/
lemma continuousLocal_nonnegative_restricted_norm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : Integrable f P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ f ω) (E : Set Ω) :
    ENNReal.ofReal (∫ ω in E, f ω ∂P)=eLpNorm f 1 (P.restrict E) := by
  calc
    _ = ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂P := ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (ae_restrict_of_ae hpos)
    _ = ∫⁻ ω in E, ‖f ω‖ₑ ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hpos] with ω hω
      rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hω]
    _ = _ := (eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict).symm

end
end ProSto.Martingales
