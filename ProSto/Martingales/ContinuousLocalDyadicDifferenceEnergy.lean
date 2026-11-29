import ProSto.Martingales.ContinuousLocalPhysicalDyadicTransforms
import ProSto.Martingales.ContinuousLocalDyadicRareQuadraticEnergy

/-! Derived L2 comparison of actual finer and coarser physical dyadic left
sums. The error splits into a deterministic small-coefficient term and the
actual quadratic energy on the derived bad event. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_dyadic_left_difference_energy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (T : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (n m : ℕ) :
    (∫ ω, (continuousLocal_physicalTerminalLeftSum M T (n+m) ω-
      continuousLocal_physicalTerminalLeftSum M T n ω)^2 ∂P) ≤
      ε^2*K^2+4*K^2*(∫ ω in continuousLocal_dyadicBadCoefficients M T ε n,
        continuousLocal_gridQuadraticSum M (continuousLocal_physicalDyadicTime (n+m))
          (T*(2 : ℕ)^(n+m)) ω ∂P) := by
  classical
  let a := continuousLocal_physicalDyadicTime (n+m)
  let H := continuousLocal_dyadicDifferenceCoefficient M n m
  let N := T*(2 : ℕ)^(n+m)
  let Q := continuousLocal_gridQuadraticSum M a N
  let B := continuousLocal_dyadicBadCoefficients M T ε n
  let G : Ω → ℝ := fun ω => ∑ i ∈ Finset.range N, (continuousLocal_gridTerm M a H i ω)^2
  have ha := continuousLocal_physicalDyadicTime_mono (n+m)
  have hH := continuousLocal_dyadicDifferenceCoefficient_measurable F M hM.stronglyAdapted n m
  have hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ 2*K :=
    hbM.mono (fun ω hω i => continuousLocal_dyadicDifferenceCoefficient_bound M K ω hω n m i)
  have hterm (i : ℕ) := continuousLocal_gridTerm_memLp hM a ha H hH K (2*K) hK (by positivity) hbM hbH i
  have hiQ : Integrable Q P := continuousLocal_gridQuadraticSum_integrable hM K hbM a ha N
  have hB : MeasurableSet B := continuousLocal_dyadicBadCoefficients_measurable M
    (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) T ε n
  have hpos (ω : Ω) : 0 ≤ Q ω := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hpoint : ∀ᵐ ω ∂P, G ω ≤ ε^2*Q ω+4*K^2*B.indicator Q ω := by
    filter_upwards [hbM,hbH] with ω hm hh
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      have hsum : G ω ≤ 4*K^2*Q ω := by
        dsimp [G,Q,continuousLocal_gridQuadraticSum]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hs : (H i ω)^2 ≤ 4*K^2 := by nlinarith [hh i,abs_nonneg (H i ω),sq_abs (H i ω)]
        simpa only [continuousLocal_gridTerm,mul_pow] using mul_le_mul_of_nonneg_right hs
          (sq_nonneg (M (a (i+1)) ω-M (a i) ω))
      nlinarith [hpos ω,sq_nonneg ε]
    · rw [Set.indicator_of_notMem hωB,mul_zero,add_zero]
      dsimp [G,Q,continuousLocal_gridQuadraticSum]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have habs : |H i ω| ≤ ε := by
        apply le_of_not_gt
        intro hbad
        exact hωB ⟨m,i,Finset.mem_range.mp hi,hbad⟩
      have hs : (H i ω)^2 ≤ ε^2 := by nlinarith [habs,abs_nonneg (H i ω),sq_abs (H i ω)]
      simpa only [continuousLocal_gridTerm,mul_pow] using mul_le_mul_of_nonneg_right hs
        (sq_nonneg (M (a (i+1)) ω-M (a i) ω))
  have hdiff : (∫ ω, (continuousLocal_physicalTerminalLeftSum M T (n+m) ω-
      continuousLocal_physicalTerminalLeftSum M T n ω)^2 ∂P)=
      ∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω => congrArg (fun x : ℝ => x^2)
      (congrFun (continuousLocal_physicalTerminalLeft_difference M T n m) ω))
  calc
    _ = ∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P := hdiff
    _ = ∑ i ∈ Finset.range N, ∫ ω, (continuousLocal_gridTerm M a H i ω)^2 ∂P :=
      continuousLocal_grid_isometry hM a ha H hH K (2*K) hK (by positivity) hbM hbH N
    _ = ∫ ω, G ω ∂P := (integral_finsetSum _ (fun i hi => (hterm i).integrable_sq)).symm
    _ ≤ ∫ ω, (ε^2*Q ω+4*K^2*B.indicator Q ω) ∂P :=
      integral_mono_ae (integrable_finsetSum _ (fun i hi => (hterm i).integrable_sq))
        ((hiQ.const_mul (ε^2)).add ((hiQ.indicator hB).const_mul (4*K^2))) hpoint
    _ = ε^2*(∫ ω, Q ω ∂P)+4*K^2*(∫ ω in B, Q ω ∂P) := by
      erw [integral_add (hiQ.const_mul (ε^2)) ((hiQ.indicator hB).const_mul (4*K^2)),
        integral_const_mul,integral_const_mul,integral_indicator hB]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (continuousLocal_gridQuadraticSum_expectation_bound hM K hK hbM a ha N) (sq_nonneg ε)
      change ε^2*(∫ ω, Q ω ∂P)+4*K^2*(∫ ω in B, Q ω ∂P) ≤
        ε^2*K^2+4*K^2*(∫ ω in B, Q ω ∂P)
      change ε^2*(∫ ω, Q ω ∂P) ≤ ε^2*K^2 at hh
      linarith


end
end ProSto.Martingales
