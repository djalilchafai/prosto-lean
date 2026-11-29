import ProSto.Brownian.ItoSourceTimeAtomGram

/-! Actual finite adapted interval families, with arbitrary overlapping or
unordered intervals. Their stochastic and time×probability Gram formulas
are derived from the original Brownian inputs. Empty index types are allowed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSource_finite_sum_product_integral {A ι κ : Type*} [MeasurableSpace A]
    [Fintype ι] [Fintype κ] (μ : Measure A) (f : ι → A → ℝ) (g : κ → A → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ k, MemLp (g k) 2 μ) :
    (∫ x, (∑ i, f i x)*(∑ k, g k x) ∂μ)=∑ i, ∑ k, ∫ x, f i x*g k x ∂μ := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum (f := fun i x => ∑ k, f i x*g k x) Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun k _ => (hf i).integrable_mul (hg k)))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum Finset.univ (fun k _ => (hf i).integrable_mul (hg k))

structure ItoSourceIntervalFamily {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (ι : Type*) where
  start : ι → ℝ≥0
  stop : ι → ℝ≥0
  ordered : ∀ i, start i ≤ stop i
  coefficient : ι → Ω → ℝ
  measurable : ∀ i, Measurable[F (start i)] (coefficient i)
  memLp : ∀ i, MemLp (coefficient i) 2 P

namespace ItoSourceIntervalFamily
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def sum (j : Fin d) (a : ItoSourceIntervalFamily P F ι) (ω : Ω) : ℝ :=
  ∑ i, itoSourceWeightedIncrement B j (a.coefficient i) (a.start i) (a.stop i) ω

def integrand (a : ItoSourceIntervalFamily P F ι) (p : ℝ × Ω) : ℝ :=
  ∑ i, itoSourceTimeAtom (a.coefficient i) (a.start i) (a.stop i) p

lemma sum_memLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) : MemLp (a.sum (B := B) j) 2 P := by
  exact memLp_finset_sum Finset.univ (fun i _ =>
    itoSourceWeightedIncrement_memLp hB j (a.ordered i) (a.measurable i) (a.memLp i))

lemma integrand_memLp (a : ItoSourceIntervalFamily P F ι) :
    MemLp a.integrand 2 ((volume : Measure ℝ).prod P) := by
  exact memLp_finset_sum Finset.univ (fun i _ => itoSourceTimeAtom_memLp P (a.coefficient i)
    ((a.measurable i).mono (F.le _) le_rfl) (a.memLp i) (a.ordered i))

lemma sum_product_gram (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    (∫ ω, a.sum (B := B) j ω*b.sum (B := B) j ω ∂P)=
      ∑ i, ∑ k, (((min (a.stop i) (b.stop k)-max (a.start i) (b.start k) : ℝ≥0) : ℝ))*
        ∫ ω, a.coefficient i ω*b.coefficient k ω ∂P := by
  unfold sum
  rw [itoSource_finite_sum_product_integral P _ _
    (fun i => itoSourceWeightedIncrement_memLp hB j (a.ordered i) (a.measurable i) (a.memLp i))
    (fun k => itoSourceWeightedIncrement_memLp hB j (b.ordered k) (b.measurable k) (b.memLp k))]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  exact itoSource_overlapping_increment_covariance hB j (a.ordered i) (b.ordered k)
    (a.measurable i) (a.memLp i) (b.measurable k) (b.memLp k)

lemma integrand_product_gram
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    (∫ p : ℝ × Ω, a.integrand p*b.integrand p ∂(volume : Measure ℝ).prod P)=
      ∑ i, ∑ k, (((min (a.stop i) (b.stop k)-max (a.start i) (b.start k) : ℝ≥0) : ℝ))*
        ∫ ω, a.coefficient i ω*b.coefficient k ω ∂P := by
  unfold integrand
  rw [itoSource_finite_sum_product_integral ((volume : Measure ℝ).prod P) _ _
    (fun i => itoSourceTimeAtom_memLp P (a.coefficient i) ((a.measurable i).mono (F.le _) le_rfl)
      (a.memLp i) (a.ordered i))
    (fun k => itoSourceTimeAtom_memLp P (b.coefficient k) ((b.measurable k).mono (F.le _) le_rfl)
      (b.memLp k) (b.ordered k))]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  exact itoSourceTimeAtom_product_integral P (a.coefficient i) (b.coefficient k)
    ((a.measurable i).mono (F.le _) le_rfl) ((b.measurable k).mono (F.le _) le_rfl)
    (a.memLp i) (b.memLp k) (a.ordered i) (b.ordered k)

/-- Actual stochastic/time-product Gram identity, without a common-grid
premise, target covariance input or coefficient fourth moments. -/
theorem product_isometry (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    (∫ ω, a.sum (B := B) j ω*b.sum (B := B) j ω ∂P)=
      ∫ p : ℝ × Ω, a.integrand p*b.integrand p ∂(volume : Measure ℝ).prod P := by
  rw [a.sum_product_gram hB j b,a.integrand_product_gram b]

end ItoSourceIntervalFamily
end
end ProSto.Brownian
