import ProSto.Brownian.ItoSourceElementaryIntegrandRefinement

/-! Dyadic common refinement and the actual difference isometry. Past
measurability of repeated coarse coefficients is derived from the actual
time order. No compatibility/isometry contract is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSourceDyadic_refined_past (T : ℝ≥0) (m k i : ℕ) :
    itoSourceDyadicGrid T m (i/2^k) ≤ itoSourceDyadicGrid T (m+k) i := by
  rw [itoSourceDyadicGrid_refinement T m k]
  apply itoSourceDyadicGrid_monotone T (m+k)
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self i (2^k)

lemma itoSourceDyadicSum_refinement {Ω : Type*} (b : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (U : ℕ → Ω → ℝ) (m k : ℕ) (ω : Ω) :
    itoSourceElementarySum b (itoSourceDyadicGrid T m) U (2^m) ω =
      itoSourceElementarySum b (itoSourceDyadicGrid T (m+k)) (fun i => U (i/2^k)) (2^(m+k)) ω := by
  have ht : (fun i => itoSourceDyadicGrid T (m+k) (2^k*i))=itoSourceDyadicGrid T m :=
    funext (fun i => (itoSourceDyadicGrid_refinement T m k i).symm)
  have hN : 2^k*2^m=2^(m+k) := by rw [pow_add]; ring
  simpa only [ht,hN] using itoSourceElementarySum_uniform_refinement b
    (itoSourceDyadicGrid T (m+k)) U (2^k) (by positivity) (2^m) ω

lemma itoSourceDyadicIntegrand_refinement {Ω : Type*} (T : ℝ≥0)
    (U : ℕ → Ω → ℝ) (m k : ℕ) (r : ℝ) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) r ω =
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (m+k))
        (fun i => U (i/2^k)) (2^(m+k)) r ω := by
  have ht : (fun i => itoSourceDyadicGrid T (m+k) (2^k*i))=itoSourceDyadicGrid T m :=
    funext (fun i => (itoSourceDyadicGrid_refinement T m k i).symm)
  have hN : 2^k*2^m=2^(m+k) := by rw [pow_add]; ring
  simpa only [ht,hN] using itoSourceElementaryCadlagIntegrand_uniform_refinement
    (itoSourceDyadicGrid T (m+k)) (itoSourceDyadicGrid_monotone T (m+k)) U
      (2^k) (by positivity) (2^m) r ω

lemma itoSourceElementarySum_sub {Ω : Type*} (b : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (U V : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    itoSourceElementarySum b τ (fun i ω => U i ω-V i ω) N ω =
      itoSourceElementarySum b τ U N ω-itoSourceElementarySum b τ V N ω := by
  unfold itoSourceElementarySum
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]

lemma itoSourceElementaryCadlagIntegrand_sub {Ω : Type*}
    (τ : ℕ → ℝ≥0) (U V : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand τ (fun i ω => U i ω-V i ω) N r ω =
      itoSourceElementaryCadlagIntegrand τ U N r ω-
        itoSourceElementaryCadlagIntegrand τ V N r ω := by
  classical
  unfold itoSourceElementaryCadlagIntegrand
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

/-- Actual difference isometry across arbitrary nested dyadic grids. The
same original Brownian space and original past coefficients are retained. -/
theorem itoSourceDyadic_difference_isometry
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (T : ℝ≥0) (m k : ℕ) (U V : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (itoSourceDyadicGrid T m i)] (U i))
    (hV : ∀ i, Measurable[F (itoSourceDyadicGrid T (m+k) i)] (V i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (hV2 : ∀ i, MemLp (V i) 2 P) :
    (∫ ω, (itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T m) U (2^m) ω-
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) ω)^2 ∂P)=
    ∫ p : ℝ × Ω, (itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) p.1 p.2)^2
        ∂(volume : Measure ℝ).prod P := by
  let D : ℕ → Ω → ℝ := fun i ω => U (i/2^k) ω-V i ω
  have hD (i : ℕ) : Measurable[F (itoSourceDyadicGrid T (m+k) i)] (D i) :=
    ((hU _).mono (F.mono (itoSourceDyadic_refined_past T m k i)) le_rfl).sub (hV i)
  have hD2 (i : ℕ) : MemLp (D i) 2 P := (hU2 _).sub (hV2 i)
  have he := itoSourceElementarySum_cadlag_product_isometry hB j
    (itoSourceDyadicGrid T (m+k)) (itoSourceDyadicGrid_monotone T (m+k)) D hD hD2 (2^(m+k))
  have hleft (ω : Ω) : itoSourceElementarySum (fun t ω => B t ω j)
      (itoSourceDyadicGrid T (m+k)) D (2^(m+k)) ω =
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T m) U (2^m) ω-
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) ω := by
    rw [show D=(fun i ω => U (i/2^k) ω-V i ω) from rfl,itoSourceElementarySum_sub]
    rw [← itoSourceDyadicSum_refinement]
  have hright (r : ℝ) (ω : Ω) : itoSourceElementaryCadlagIntegrand
      (itoSourceDyadicGrid T (m+k)) D (2^(m+k)) r ω =
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) r ω-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) r ω := by
    rw [show D=(fun i ω => U (i/2^k) ω-V i ω) from rfl,itoSourceElementaryCadlagIntegrand_sub]
    rw [← itoSourceDyadicIntegrand_refinement]
  simpa only [hleft,hright] using he

end
end ProSto.Brownian
