import ProSto.Brownian.KolmogorovDyadicGridMoments

/-! Source `kolcon` (1512–1535): absorb finitely many exceptional initial
levels into a finite pathwise constant. This is not yet dyadic chaining,
Hölder extension, or a continuous modification theorem. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- Deterministic finite-prefix step, with a finite constant in NNReal. -/
theorem kolcon_finite_prefix_constant
    (D : (n : ℕ) → Fin (2^n) → ℝ≥0) (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hevent : ∀ᶠ n in atTop, ∀ i, D n i ≤ r n) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ n i, D n i ≤ C*r n := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let C : ℝ≥0 := max 1 ((Finset.range N).sup
    (fun n => (Finset.univ : Finset (Fin (2^n))).sup (fun i => D n i/r n)))
  refine ⟨C, le_max_left _ _, fun n i => ?_⟩
  apply (div_le_iff₀ (hr n)).mp
  by_cases hn : n < N
  · exact (Finset.le_sup (f := fun i => D n i/r n) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun n => (Finset.univ : Finset (Fin (2^n))).sup
        (fun i => D n i/r n)) (Finset.mem_range.mpr hn)).trans (le_max_right _ _))
  · exact ((div_le_iff₀ (hr n)).mpr (by simpa only [one_mul] using hN n (le_of_not_gt hn) i)).trans
      (le_max_left _ _)

/-- A finite multiplicative edge bound at every dyadic level, derived from
source moments and Borel–Cantelli for actual metric-valued processes. -/
theorem kolcon_actual_dyadic_uniform_bound
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε γ : ℝ) (hp : 0 < p)
    (hgap : γ*p < ε) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ n (i : Fin (2^n)),
      edist (X (kolconDyadicTime n (i.val+1)) ω) (X (kolconDyadicTime n i.val) ω) ≤
        C*(2 : ℝ≥0∞)^(-γ*n) := by
  have hE := kolcon_actual_dyadic_edges_eventually P X p ε γ hp hgap c hc hm hbound
  filter_upwards [hE] with ω hω
  let D : (n : ℕ) → Fin (2^n) → ℝ≥0 := fun n i =>
    nndist (X (kolconDyadicTime n (i.val+1)) ω) (X (kolconDyadicTime n i.val) ω)
  let r : ℕ → ℝ≥0 := fun n => (2 : ℝ≥0)^(-γ*n)
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hcoe (n : ℕ) : ((r n : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)^(-γ*n) := by
    have hh := ENNReal.coe_rpow_of_ne_zero (x := (2 : ℝ≥0)) (by norm_num) (-γ*n)
    norm_num only [ENNReal.coe_ofNat] at hh
    exact hh
  have hEr : ∀ᶠ n in atTop, ∀ i, D n i ≤ r n := by
    filter_upwards [hω] with n hn
    intro i
    have hi := (hn i).le
    rw [edist_nndist, ← hcoe n] at hi
    exact ENNReal.coe_le_coe.mp hi
  obtain ⟨C, hC, hboundC⟩ := kolcon_finite_prefix_constant D r hr hEr
  refine ⟨C, hC, fun n i => ?_⟩
  have hi := ENNReal.coe_le_coe.mpr (hboundC n i)
  rw [ENNReal.coe_mul, hcoe n] at hi
  simpa only [D, ← edist_nndist] using hi

end ProSto.Brownian
