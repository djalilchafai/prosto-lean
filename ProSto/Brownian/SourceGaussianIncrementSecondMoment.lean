import ProSto.Brownian.IncrementVarianceMinAlgebra
import ProSto.Brownian.DisjointIncrementCovarianceAlgebra
import Mathlib.Probability.BrownianMotion.Basic

/-! The second moments of successive increments in the reverse Brownian
characterization (`ch-brownien.tex`, lines 299–313). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Expanding the product of two increments of a centered Gaussian process
with the minimum kernel gives the four minimum terms in the source. -/
theorem gaussian_increment_product_four_min
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hG : IsGaussianProcess X P)
    (hMoment : ∀ s t, ∫ ω, X s ω * X t ω ∂P = min (s : ℝ) (t : ℝ))
    (s t u v : ℝ≥0) :
    (∫ ω, (X t ω - X s ω) * (X v ω - X u ω) ∂P) =
      min (t : ℝ) v + min (s : ℝ) u - min (t : ℝ) u - min (s : ℝ) v := by
  let : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hL (r : ℝ≥0) := (hG.hasGaussianLaw_eval r).memLp_two
  have hM (r q : ℝ≥0) : Integrable (fun ω => X r ω * X q ω) P :=
    (hL r).integrable_mul (hL q)
  have expand : (fun ω => (X t ω - X s ω) * (X v ω - X u ω)) =
      fun ω => (X t ω * X v ω + X s ω * X u ω) - X t ω * X u ω - X s ω * X v ω := by
    funext ω
    ring
  have hAdd : Integrable (fun ω => X t ω * X v ω + X s ω * X u ω) P :=
    (hM t v).add (hM s u)
  have hSub : Integrable (fun ω => X t ω * X v ω + X s ω * X u ω - X t ω * X u ω) P :=
    hAdd.sub (hM t u)
  rw [expand, integral_sub hSub (hM s v), integral_sub hAdd (hM t u),
    integral_add (hM t v) (hM s u)]
  simp only [hMoment]

/-- Under the minimum kernel, the covariance matrix of consecutive centered
increments has the lengths of the intervals on the diagonal. -/
theorem gaussian_successive_increment_covariance_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hG : IsGaussianProcess X P) (hMean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hMoment : ∀ s t, ∫ ω, X s ω * X t ω ∂P = min (s : ℝ) (t : ℝ))
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0) (hu : Monotone u) (i j : Fin n) :
    let D := fun (k : Fin n) ω => X (u k.succ) ω - X (u k.castSucc) ω
    covariance (D i) (D j) P = (∫ ω, D i ω * D j ω ∂P) ∧
    (∫ ω, D i ω * D j ω ∂P) = if i = j then (u i.succ : ℝ) - u i.castSucc else 0 := by
  dsimp only
  let : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hL (r : ℝ≥0) := (hG.hasGaussianLaw_eval r).memLp_two
  have hM (r : ℝ≥0) := (hL r).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hu' : Monotone (fun i => (u i : ℝ)) := fun _ _ hij => hu hij
  constructor
  · have hD (k : Fin n) : MemLp (fun ω => X (u k.succ) ω - X (u k.castSucc) ω) 2 P :=
      (hL _).sub (hL _)
    rw [covariance_eq_sub (hD i) (hD j)]
    simp [integral_sub (hM _) (hM _), hMean]
  · rw [gaussian_increment_product_four_min hG hMoment]
    split_ifs with heq
    · subst j
      exact increment_variance_min_eq_sub (by positivity) (hu' (Fin.castSucc_le_succ i))
    · rcases lt_or_gt_of_ne heq with hij | hji
      · exact disjoint_increment_covariance_min_eq_zero (hu' (Fin.castSucc_le_succ i))
          (hu' (Fin.succ_le_castSucc_iff.mpr hij)) (hu' (Fin.castSucc_le_succ j))
      · have h := disjoint_increment_covariance_min_eq_zero (hu' (Fin.castSucc_le_succ j))
          (hu' (Fin.succ_le_castSucc_iff.mpr hji)) (hu' (Fin.castSucc_le_succ i))
        simpa only [min_comm (u j.succ : ℝ), min_comm (u j.castSucc : ℝ)] using
          (by linarith only [h] : min (u j.succ : ℝ) (u i.succ) +
            min (u j.castSucc : ℝ) (u i.castSucc) - min (u j.castSucc : ℝ) (u i.succ) -
            min (u j.succ : ℝ) (u i.castSucc) = 0)

/-- The complete increment vector is jointly Gaussian and each coordinate is centered. -/
theorem gaussian_successive_increment_vector_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hG : IsGaussianProcess X P) (hMean : ∀ t, ∫ ω, X t ω ∂P = 0)
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0) :
    HasGaussianLaw (fun ω (i : Fin n) => X (u i.succ) ω - X (u i.castSucc) ω) P ∧
      ∀ i : Fin n, (∫ ω, X (u i.succ) ω - X (u i.castSucc) ω ∂P) = 0 := by
  let : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hi (t : ℝ≥0) := (hG.hasGaussianLaw_eval t).memLp_two.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  refine ⟨hG.hasGaussianLaw_increments, fun i => ?_⟩
  rw [integral_sub (hi _) (hi _), hMean, hMean, sub_self]

end ProSto.Brownian
