import ProSto.Brownian.ItoSourceFiniteIntervalFamilies
import ProSto.Brownian.ItoSourceDyadicL2Isometry

/-! Actual difference isometry for arbitrary finite adapted interval
families, without common horizon or common partition assumptions. Family
operations and both raw finite-sum identities are explicitly derived. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceIntervalFamily
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def neg (a : ItoSourceIntervalFamily P F ι) : ItoSourceIntervalFamily P F ι where
  start := a.start
  stop := a.stop
  ordered := a.ordered
  coefficient := fun i ω => -a.coefficient i ω
  measurable := fun i => (a.measurable i).neg
  memLp := fun i => (a.memLp i).neg

def append (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    ItoSourceIntervalFamily P F (Sum ι κ) where
  start := Sum.elim a.start b.start
  stop := Sum.elim a.stop b.stop
  ordered := fun i => by cases i with
    | inl i => exact a.ordered i
    | inr k => exact b.ordered k
  coefficient := Sum.elim a.coefficient b.coefficient
  measurable := fun i => by cases i with
    | inl i => exact a.measurable i
    | inr k => exact b.measurable k
  memLp := fun i => by cases i with
    | inl i => exact a.memLp i
    | inr k => exact b.memLp k

lemma sum_neg (a : ItoSourceIntervalFamily P F ι) (j : Fin d) (ω : Ω) :
    a.neg.sum (B := B) j ω= -a.sum (B := B) j ω := by
  simp [sum,neg,itoSourceWeightedIncrement,Finset.sum_neg_distrib]

lemma integrand_neg (a : ItoSourceIntervalFamily P F ι) (p : ℝ × Ω) :
    a.neg.integrand p= -a.integrand p := by
  classical
  unfold integrand
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change (if p.1∈Ioc (a.start i : ℝ) (a.stop i : ℝ) then -a.coefficient i p.2 else 0)=
    -(if p.1∈Ioc (a.start i : ℝ) (a.stop i : ℝ) then a.coefficient i p.2 else 0)
  split_ifs <;> simp

lemma sum_append (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ)
    (j : Fin d) (ω : Ω) : (a.append b).sum (B := B) j ω=a.sum (B := B) j ω+b.sum (B := B) j ω := by
  simp [sum,append,Fintype.sum_sum_type]

lemma integrand_append (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ)
    (p : ℝ × Ω) : (a.append b).integrand p=a.integrand p+b.integrand p := by
  simp [integrand,append,Fintype.sum_sum_type]

/-- No sorting/refinement premise appears: arbitrary overlapping families
have the same original-space and actual time-product squared difference. -/
theorem difference_isometry (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    (∫ ω, (a.sum (B := B) j ω-b.sum (B := B) j ω)^2 ∂P)=
      ∫ p : ℝ × Ω, (a.integrand p-b.integrand p)^2 ∂(volume : Measure ℝ).prod P := by
  have he := (a.append b.neg).product_isometry hB j (a.append b.neg)
  simpa only [sum_append,sum_neg,integrand_append,integrand_neg,pow_two,sub_eq_add_neg] using he

theorem difference_L2_isometry (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    eLpNorm (fun ω => a.sum (B := B) j ω-b.sum (B := B) j ω) 2 P=
      eLpNorm (fun p : ℝ × Ω => a.integrand p-b.integrand p) 2 ((volume : Measure ℝ).prod P) := by
  have hX : MemLp (fun ω => a.sum (B := B) j ω-b.sum (B := B) j ω) 2 P := by
    convert (a.sum_memLp hB j).sub (b.sum_memLp hB j) using 1
  have hY : MemLp (fun p : ℝ × Ω => a.integrand p-b.integrand p) 2
      ((volume : Measure ℝ).prod P) := by
    convert a.integrand_memLp.sub b.integrand_memLp using 1
  rw [itoSource_real_L2_norm_square_formula _ hX,itoSource_real_L2_norm_square_formula _ hY,
    a.difference_isometry hB j b]

end ItoSourceIntervalFamily
end
end ProSto.Brownian
