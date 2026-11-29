import ProSto.Brownian.PreBrownianHilbertGaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! Source `premb` (1411–1419): joint Gaussianity is derived from the
constructed Hilbert map's linearity and scalar Gaussian limits. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (hind : iIndepFun X P)

theorem preBrownianHilbertVariable_linearCombination {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (f : ι → H) :
    preBrownianHilbertVariable P X hX e hind (∑ i, c i • f i) =ᵐ[P]
      (fun ω => ∑ i, c i • preBrownianHilbertVariable P X hX e hind (f i) ω) := by
  change ((preBrownianHilbertIsometry P X hX e hind (∑ i, c i • f i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] _
  simp only [map_sum, map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => c i • preBrownianHilbertIsometry P X hX e hind (f i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i)
      (preBrownianHilbertIsometry P X hX e hind (f i)))] with ω hsum hterm
  exact hsum.trans (Finset.sum_congr rfl (fun i _ => hterm i))

theorem preBrownianHilbertVariable_finite_gaussian {ι : Type*} [Fintype ι]
    (f : ι → H) : HasGaussianLaw (fun ω i => preBrownianHilbertVariable P X hX e hind (f i) ω) P := by
  classical
  have hm : Measurable (fun ω i => preBrownianHilbertVariable P X hX e hind (f i) ω) :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
  refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  let c : ι → ℝ := fun i => L (fun j => if i=j then 1 else 0)
  have hg := preBrownianHilbertVariable_gaussian P X hX e hind (∑ i, c i • f i)
  have he := preBrownianHilbertVariable_linearCombination P X hX e hind c f
  have hL : (fun ω => L (fun i => preBrownianHilbertVariable P X hX e hind (f i) ω)) =ᵐ[P]
      preBrownianHilbertVariable P X hX e hind (∑ i, c i • f i) := by
    filter_upwards [he] with ω hω
    rw [hω]
    convert L.toLinearMap.pi_apply_eq_sum_univ (fun i => preBrownianHilbertVariable P X hX e hind (f i) ω) using 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [Measure.map_map L.continuous.measurable hm]
  exact (hg.congr hL.symm).isGaussian_map

theorem preBrownianHilbertVariable_isGaussianProcess {T : Type*} (f : T → H) :
    IsGaussianProcess (fun t => preBrownianHilbertVariable P X hX e hind (f t)) P where
  hasGaussianLaw I := preBrownianHilbertVariable_finite_gaussian P X hX e hind (fun i : I => f i)

end ProSto.Brownian
