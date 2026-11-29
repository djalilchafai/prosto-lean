import ProSto.Martingales.ContinuousLocalGridEnergy

/-! Generic finite predictable-transform comparison on an actual measurable
bad event. All energy identities and grid bounds are derived; the elementary
coefficient bounds here are internal finite-data hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_gridCoefficient_event_energy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i))
    (K L ε : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L)
    (N : ℕ) (B : Set Ω) (hBmeas : MeasurableSet B)
    (hsmall : ∀ᵐ ω ∂P, ω ∉ B → ∀ i<N, |H i ω| ≤ ε) :
    (∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P) ≤
      ε^2*K^2+L^2*(∫ ω in B, continuousLocal_gridQuadraticSum M a N ω ∂P) := by
  classical
  let Q := continuousLocal_gridQuadraticSum M a N
  let G : Ω → ℝ := fun ω => ∑ i ∈ Finset.range N, (continuousLocal_gridTerm M a H i ω)^2
  have hterm (i : ℕ) := continuousLocal_gridTerm_memLp hM a ha H hH K (L) hK (by positivity) hbM hbH i
  have hiQ : Integrable Q P := continuousLocal_gridQuadraticSum_integrable hM K hbM a ha N
  have hB : MeasurableSet B := hBmeas
  have hpos (ω : Ω) : 0 ≤ Q ω := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hpoint : ∀ᵐ ω ∂P, G ω ≤ ε^2*Q ω+L^2*B.indicator Q ω := by
    filter_upwards [hbM,hbH,hsmall] with ω hm hh hsmallω
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      have hsum : G ω ≤ L^2*Q ω := by
        dsimp [G,Q,continuousLocal_gridQuadraticSum]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hs : (H i ω)^2 ≤ L^2 := by nlinarith [hh i,abs_nonneg (H i ω),sq_abs (H i ω)]
        simpa only [continuousLocal_gridTerm,mul_pow] using mul_le_mul_of_nonneg_right hs
          (sq_nonneg (M (a (i+1)) ω-M (a i) ω))
      nlinarith [hpos ω,sq_nonneg ε]
    · rw [Set.indicator_of_notMem hωB,mul_zero,add_zero]
      dsimp [G,Q,continuousLocal_gridQuadraticSum]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have habs : |H i ω| ≤ ε := hsmallω hωB i (Finset.mem_range.mp hi)
      have hs : (H i ω)^2 ≤ ε^2 := by nlinarith [habs,abs_nonneg (H i ω),sq_abs (H i ω)]
      simpa only [continuousLocal_gridTerm,mul_pow] using mul_le_mul_of_nonneg_right hs
        (sq_nonneg (M (a (i+1)) ω-M (a i) ω))
  calc
    (∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P) = ∑ i ∈ Finset.range N, ∫ ω, (continuousLocal_gridTerm M a H i ω)^2 ∂P :=
      continuousLocal_grid_isometry hM a ha H hH K (L) hK (by positivity) hbM hbH N
    _ = ∫ ω, G ω ∂P := (integral_finsetSum _ (fun i hi => (hterm i).integrable_sq)).symm
    _ ≤ ∫ ω, (ε^2*Q ω+L^2*B.indicator Q ω) ∂P :=
      integral_mono_ae (integrable_finsetSum _ (fun i hi => (hterm i).integrable_sq))
        ((hiQ.const_mul (ε^2)).add ((hiQ.indicator hB).const_mul (L^2))) hpoint
    _ = ε^2*(∫ ω, Q ω ∂P)+L^2*(∫ ω in B, Q ω ∂P) := by
      erw [integral_add (hiQ.const_mul (ε^2)) ((hiQ.indicator hB).const_mul (L^2)),
        integral_const_mul,integral_const_mul,integral_indicator hB]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (continuousLocal_gridQuadraticSum_expectation_bound hM K hK hbM a ha N) (sq_nonneg ε)
      change ε^2*(∫ ω, Q ω ∂P)+L^2*(∫ ω in B, Q ω ∂P) ≤
        ε^2*K^2+L^2*(∫ ω in B, Q ω ∂P)
      change ε^2*(∫ ω, Q ω ∂P) ≤ ε^2*K^2 at hh
      linarith

end
end ProSto.Martingales
