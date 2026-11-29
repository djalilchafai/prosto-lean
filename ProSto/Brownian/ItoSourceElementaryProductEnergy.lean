import ProSto.Brownian.ItoSourceElementaryEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! The elementary Itô isometry in the actual product-measure Hilbert
space, rather than only a finite energy formula. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma itoSourceElementaryIntegrand_memLp_section
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (hU2 : ∀ i, MemLp (U i) 2 P)
    (n : ℕ) (r : ℝ) : MemLp (itoSourceElementaryIntegrand τ U n r) 2 P := by
  induction n with
  | zero =>
      convert (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P) using 1
      funext ω
      simp [itoSourceElementaryIntegrand]
  | succ n ih =>
      have hcell : MemLp (itoSourceElementaryCell τ U n r) 2 P := by
        unfold itoSourceElementaryCell
        split_ifs
        · exact hU2 n
        · exact memLp_const 0
      convert ih.add hcell using 1
      funext ω
      simp [itoSourceElementaryIntegrand, Finset.sum_range_succ]

lemma itoSourceElementaryIntegrand_product_square_integrable
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    Integrable (fun q : ℝ × Ω => (itoSourceElementaryIntegrand τ U n q.1 q.2)^2)
      ((volume : Measure ℝ).prod P) := by
  have hm := (itoSourceElementaryIntegrand_measurable τ U hU n).pow_const 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun r =>
    (itoSourceElementaryIntegrand_memLp_section τ U hU2 n r).integrable_sq), ?_⟩
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
    (itoSourceElementaryIntegrand_energy τ hτ U hU2 n).1

lemma itoSourceElementaryIntegrand_product_memLp
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    MemLp (fun q : ℝ × Ω => itoSourceElementaryIntegrand τ U n q.1 q.2) 2
      ((volume : Measure ℝ).prod P) :=
  (memLp_two_iff_integrable_sq (itoSourceElementaryIntegrand_measurable τ U hU n).aestronglyMeasurable).mpr
    (itoSourceElementaryIntegrand_product_square_integrable τ hτ U hU hU2 n)

lemma itoSourceElementaryIntegrand_product_energy
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    (∫ q : ℝ × Ω, (itoSourceElementaryIntegrand τ U n q.1 q.2)^2
      ∂(volume : Measure ℝ).prod P) =
      ∑ i ∈ Finset.range n, ((τ (i+1) : ℝ) - (τ i : ℝ)) * ∫ ω, (U i ω)^2 ∂P := by
  rw [integral_prod _ (itoSourceElementaryIntegrand_product_square_integrable τ hτ U hU hU2 n)]
  exact (itoSourceElementaryIntegrand_energy τ hτ U hU2 n).2

/-- Actual elementary random-integrand Itô isometry on the source
probability space, with genuine time×probability L2 norm on the right. -/
theorem itoSourceElementarySum_product_isometry
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable[F (τ i)] (U i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (n : ℕ) :
    (∫ ω, (itoSourceElementarySum (fun t ω => B t ω j) τ U n ω)^2 ∂P) =
      ∫ q : ℝ × Ω, (itoSourceElementaryIntegrand τ U n q.1 q.2)^2
        ∂(volume : Measure ℝ).prod P := by
  rw [itoSourceElementarySum_isometry hB j τ hτ U hU hU2 n,
    itoSourceElementaryIntegrand_product_energy τ hτ U
      (fun i => (hU i).mono (F.le (τ i)) le_rfl) hU2 n]

end
end ProSto.Brownian
