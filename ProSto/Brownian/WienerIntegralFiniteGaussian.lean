import ProSto.Brownian.WienerIntegralGaussianLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! Finite joint Gaussianity derived from the actual completed linear integral. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerVariable_linearCombination {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (f : ι → SourceWienerHilbert) :
    sourceWienerVariable P B hB (∑ i, c i • f i) =ᵐ[P]
      (fun ω => ∑ i, c i • sourceWienerVariable P B hB (f i) ω) := by
  change ((sourceWienerIntegral P B hB (∑ i, c i • f i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] _
  simp only [map_sum, map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => c i • sourceWienerIntegral P B hB (f i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i)
      (sourceWienerIntegral P B hB (f i)))] with ω hsum hterm
  exact hsum.trans (Finset.sum_congr rfl (fun i _ => hterm i))

theorem sourceWienerVariable_finite_gaussian {ι : Type*} [Fintype ι]
    (f : ι → SourceWienerHilbert) : HasGaussianLaw (fun ω i => sourceWienerVariable P B hB (f i) ω) P := by
  classical
  have hm : Measurable (fun ω i => sourceWienerVariable P B hB (f i) ω) :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  let c : ι → ℝ := fun i => L (fun j => if i=j then 1 else 0)
  have hg := sourceWienerVariable_gaussian P B hB (∑ i, c i • f i)
  have he := sourceWienerVariable_linearCombination P B hB c f
  have hL : (fun ω => L (fun i => sourceWienerVariable P B hB (f i) ω)) =ᵐ[P]
      sourceWienerVariable P B hB (∑ i, c i • f i) := by
    filter_upwards [he] with ω hω
    rw [hω]
    convert L.toLinearMap.pi_apply_eq_sum_univ (fun i => sourceWienerVariable P B hB (f i) ω) using 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [Measure.map_map L.continuous.measurable hm]
  exact (hg.congr hL.symm).isGaussian_map

theorem sourceWienerVariable_isGaussianProcess {T : Type*} (f : T → SourceWienerHilbert) :
    IsGaussianProcess (fun t => sourceWienerVariable P B hB (f t)) P where
  hasGaussianLaw I := sourceWienerVariable_finite_gaussian P B hB (fun i : I => f i)

end ProSto.Brownian
