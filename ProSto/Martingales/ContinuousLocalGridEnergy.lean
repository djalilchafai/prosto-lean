import ProSto.Martingales.ContinuousLocalGridIsometry
import ProSto.Martingales.ContinuousLocalSimpleQuadraticVariation

/-! Uniform finite-grid energy estimates from the derived predictable
isometry and actual martingale boundedness. No quadratic-sum energy bound is
assumed. Repeated grid times and arbitrary finite initial values are retained. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_gridQuadraticSum {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, (M (a (i+1)) ω-M (a i) ω)^2

lemma continuousLocal_gridQuadraticSum_eq_clamped {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    continuousLocal_gridQuadraticSum M a N=continuousLocal_simpleQuadraticSum M a N (a N) := by
  funext ω
  unfold continuousLocal_gridQuadraticSum continuousLocal_simpleQuadraticSum
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i+1 ≤ N := by have := Finset.mem_range.mp hi;omega
  rw [min_eq_right (ha hiN),min_eq_right (ha (by omega : i ≤ N))]

lemma continuousLocal_gridLeftTransform_eq {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    continuousLocal_gridTransform M a (fun i => M (a i)) N=
      continuousLocal_simpleLeftSum M a N (a N) := by
  funext ω
  unfold continuousLocal_gridTransform continuousLocal_gridTerm continuousLocal_simpleLeftSum
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i+1 ≤ N := by have := Finset.mem_range.mp hi;omega
  rw [min_eq_right (ha hiN),min_eq_right (ha (by omega : i ≤ N))]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_gridQuadraticSum_integrable (hM : Martingale M F P)
    (K : ℝ) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    Integrable (continuousLocal_gridQuadraticSum M a N) P := by
  rw [continuousLocal_gridQuadraticSum_eq_clamped M a ha N]
  exact continuousLocal_simpleQuadraticSum_integrable hM K
    (hbM.mono (fun ω hω t => by simpa only [Real.norm_eq_abs] using hω t)) a N (a N)

 theorem continuousLocal_gridEnergy_bound (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (H : ℕ → Ω → ℝ)
    (hH : ∀ i, StronglyMeasurable[F (a i)] (H i)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (hbH : ∀ᵐ ω ∂P, ∀ i, |H i ω| ≤ L) (N : ℕ) :
    (∫ ω, (continuousLocal_gridTransform M a H N ω)^2 ∂P) ≤
      L^2*(∫ ω, continuousLocal_gridQuadraticSum M a N ω ∂P) := by
  have h2 (t : ℝ≥0) : MemLp (M t) 2 P := MemLp.of_bound
    ((hM.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable K
    (hbM.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω t))
  have hi (i : ℕ) : Integrable (fun ω => (M (a (i+1)) ω-M (a i) ω)^2) P :=
    ((h2 _).sub (h2 _)).integrable_sq
  rw [continuousLocal_grid_isometry hM a ha H hH K L hK hL hbM hbH N]
  calc
    _ ≤ ∑ i ∈ Finset.range N, L^2*(∫ ω, (M (a (i+1)) ω-M (a i) ω)^2 ∂P) := by
      apply Finset.sum_le_sum
      intro i hiN
      rw [← integral_const_mul]
      apply integral_mono_ae
        (continuousLocal_gridTerm_memLp hM a ha H hH K L hK hL hbM hbH i).integrable_sq
        ((hi i).const_mul (L^2))
      filter_upwards [hbH] with ω hω
      have hh : (H i ω)^2 ≤ L^2 := by nlinarith [hω i,abs_nonneg (H i ω),sq_abs (H i ω)]
      simpa only [continuousLocal_gridTerm,mul_pow] using
        mul_le_mul_of_nonneg_right hh (sq_nonneg (M (a (i+1)) ω-M (a i) ω))
    _ = _ := by
      rw [← Finset.mul_sum,← integral_finsetSum _ (fun i hiN => hi i)]
      rfl

 theorem continuousLocal_gridQuadraticSum_expectation_bound (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    (∫ ω, continuousLocal_gridQuadraticSum M a N ω ∂P) ≤ K^2 := by
  rw [continuousLocal_gridQuadraticSum_eq_clamped M a ha N]
  exact continuousLocal_simpleQuadraticSum_expectation_bound hM K hK
    (hbM.mono (fun ω hω t => by simpa only [Real.norm_eq_abs] using hω t)) a ha N (a N)

 theorem continuousLocal_gridLeftEnergy_bound (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (N : ℕ) :
    (∫ ω, (continuousLocal_gridTransform M a (fun i => M (a i)) N ω)^2 ∂P) ≤ K^4 := by
  have hh := continuousLocal_gridEnergy_bound hM a ha (fun i => M (a i))
    (fun i => hM.stronglyMeasurable _) K K hK hK hbM (hbM.mono (fun ω hω i => hω (a i))) N
  have hq := continuousLocal_gridQuadraticSum_expectation_bound hM K hK hbM a ha N
  nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg K)]

end
end ProSto.Martingales
