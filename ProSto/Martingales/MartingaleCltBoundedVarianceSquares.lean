import ProSto.Martingales.MartingaleCltConditionalTails

/-! Active `tlcm-trunc` (b): integrate the actual conditional-tail bound.
Bounded total conditional variance supplies the integrability of its squared
increments; no fourth moment of the original increments is assumed. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleCltConditionalVariance_le_total
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n k : ℕ) (hk : k < n) :
    martingaleCltConditionalVariance P ℱ X k ≤ᵐ[P]
      fun ω => martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n := by
  have hall := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  filter_upwards [hall] with ω hω
  exact Finset.single_le_sum (fun j _ => hω j) (Finset.mem_range.mpr hk)

theorem martingaleCltConditionalVariance_square_integrable
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n : ℕ) (C : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C)
    (k : ℕ) (hk : k < n) :
    Integrable (fun ω => (martingaleCltConditionalVariance P ℱ X k ω)^2) P := by
  have hbound : ∀ᵐ ω ∂P, ‖martingaleCltConditionalVariance P ℱ X k ω‖ ≤ C := by
    filter_upwards [martingaleCltConditionalVariance_nonneg P ℱ X k,
      martingaleCltConditionalVariance_le_total P ℱ X n k hk,hV] with ω hn hle htop
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hle.trans htop
  have hm : AEStronglyMeasurable (martingaleCltConditionalVariance P ℱ X k) P :=
    integrable_condExp.aestronglyMeasurable
  exact (MemLp.of_bound (p := (2 : ℝ≥0∞)) hm C hbound).integrable_sq

/-- The precise integrated estimate used to derive the source's part (b).
Only the actual total variance bound is assumed. -/
theorem martingaleCltConditionalVariance_integral_squares_le
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) ≤
      C * (δ^2 + ∫ ω, martingaleCltPrefix (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n ∂P) := by
  have hs : Integrable (fun ω => ∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P ℱ X k ω)^2) P :=
    integrable_finsetSum _ fun k hk =>
      martingaleCltConditionalVariance_square_integrable P ℱ X n C hV k (Finset.mem_range.mp hk)
  have ht : Integrable (fun ω => martingaleCltPrefix
      (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n) P :=
    integrable_finsetSum _ fun _ _ => integrable_condExp
  have hupper := ((integrable_const (δ^2)).add ht).const_mul C
  have hpoint : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P ℱ X k ω)^2) ≤
      C * (δ^2 + martingaleCltPrefix (fun k => martingaleCltConditionalTail P ℱ X δ k ω) n) := by
    have htails := ae_all_iff.mpr (martingaleCltConditionalTail_nonneg P ℱ X δ)
    filter_upwards [martingaleCltConditionalVariance_squares_bound P ℱ X hX hX2 δ hδ n,
      hV,htails] with ω hω hvω htω
    apply hω.trans
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hvω (add_nonneg (sq_nonneg δ)
      (Finset.sum_nonneg fun k _ => htω k))
  apply (integral_mono_ae hs hupper hpoint).trans_eq
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (δ^2)) ht]
  simp

/-- Numerical epsilon argument used after the actual integrated estimate.
It makes no probabilistic claim and assumes no characteristic-function or
variance-square limit. -/
theorem martingaleClt_small_parameter_squeeze (a : ℕ → ℝ) (L : ℝ → ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ n, a n ≤ C*(δ^2 + L δ n))
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto (L δ) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 (ε / (4*(C+1)))
  have hden : 0 < 4*(C+1) := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / (4*(C+1)) := min_le_right _ _
  have hprod : δ*(4*(C+1)) ≤ ε := (le_div_iff₀ hden).mp hδε
  have hsquare : δ^2 ≤ δ := by nlinarith
  have hsmall := (hL δ hδ).eventually (gt_mem_nhds (sq_pos_of_pos hδ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ha n)]
  have htail : L δ n < δ^2 := hN n hn
  have hab := hbound δ hδ n
  have hcprod : C*(δ^2 + L δ n) ≤ 2*C*δ := by nlinarith
  have hfinal : 2*C*δ < ε := by nlinarith
  exact (hab.trans hcprod).trans_lt hfinal

/-- Full conclusion of active `tlcm-trunc` (b), under its original bounded
variance / expected Lindeberg assumptions. The variance-convergence clause
in (a) is unnecessary for this particular consequence. -/
theorem martingaleClt_bounded_variance_squares_tendsto
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hX : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ n, ∀ᵐ ω ∂P,
      martingaleCltPrefix (fun k => martingaleCltConditionalVariance P (ℱ n) (X n) k ω) n ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltPrefix
        (fun k => martingaleCltConditionalTail P (ℱ n) (X n) δ k ω) n ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2 ∂P) atTop (𝓝 0) := by
  apply martingaleClt_small_parameter_squeeze _ _ C hC
    (fun n => integral_nonneg fun ω => Finset.sum_nonneg fun k _ => sq_nonneg _)
    (fun δ hδ n => martingaleCltConditionalVariance_integral_squares_le P (ℱ n) (X n)
      (hX n) (hX2 n) n C hC (hV n) δ hδ.le)
  exact hL

end ProSto.Martingales
