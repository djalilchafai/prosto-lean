import ProSto.Brownian.ItoSourceDeterministicHorizonCutoff
import ProSto.Brownian.ItoSourceCompactEvaluation

/-! Deterministically stopped actual elementary processes remain genuine
finite adapted interval sums, even when the stopping time lies inside a
cell. Coefficients of wholly future cells are zeroed before their start
is moved, preserving the original filtration without added hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceIntervalFamily
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι]

def stopped (a : ItoSourceIntervalFamily P F ι) (t : ℝ≥0) : ItoSourceIntervalFamily P F ι where
  start := fun i => min t (a.start i)
  stop := fun i => min t (a.stop i)
  ordered := fun i => min_le_min_left t (a.ordered i)
  coefficient := fun i ω => if a.start i ≤ t then a.coefficient i ω else 0
  measurable := by
    intro i
    by_cases hi : a.start i ≤ t
    · have hh : Measurable[F (min t (a.start i))] (a.coefficient i) :=
        (a.measurable i).mono (F.mono (by rw [min_eq_right hi])) le_rfl
      simpa only [ite_eq_left hi] using hh
    · simpa only [ite_eq_right hi] using (measurable_const : Measurable[F (min t (a.start i))] (fun _ : Ω => (0 : ℝ)))
  memLp := by
    intro i
    by_cases hi : a.start i ≤ t
    · simpa only [ite_eq_left hi] using a.memLp i
    · simpa only [ite_eq_right hi] using (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)

lemma stopped_sum {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (a : ItoSourceIntervalFamily P F ι) (t : ℝ≥0) (j : Fin d) (ω : Ω) :
    (a.stopped t).sum (B := B) j ω =
      ∑ i, a.coefficient i ω*(B (min t (a.stop i)) ω j-B (min t (a.start i)) ω j) := by
  apply Finset.sum_congr rfl
  intro i hi
  change (if a.start i ≤ t then a.coefficient i ω else 0)*
    (B (min t (a.stop i)) ω j-B (min t (a.start i)) ω j) = _
  by_cases h : a.start i ≤ t
  · rw [ite_eq_left h]
  · have hts : t ≤ a.start i := (lt_of_not_ge h).le
    have htv : t ≤ a.stop i := hts.trans (a.ordered i)
    simp only [ite_eq_right h,min_eq_left hts,min_eq_left htv,sub_self,mul_zero,zero_mul]

lemma stopped_integrand (a : ItoSourceIntervalFamily P F ι) (t : ℝ≥0) (p : ℝ × Ω) :
    (a.stopped t).integrand p =
      (Ioc (0 : ℝ) (t : ℝ) ×ˢ univ).indicator a.integrand p := by
  classical
  have hcell (i : ι) : itoSourceTimeAtom ((a.stopped t).coefficient i)
      ((a.stopped t).start i) ((a.stopped t).stop i) p =
      (Ioc (0 : ℝ) (t : ℝ) ×ˢ univ).indicator
        (itoSourceTimeAtom (a.coefficient i) (a.start i) (a.stop i)) p := by
    change (if p.1 ∈ Ioc ((min t (a.start i) : ℝ≥0) : ℝ) ((min t (a.stop i) : ℝ≥0) : ℝ)
      then (if a.start i ≤ t then a.coefficient i p.2 else 0) else 0) = _
    by_cases hi : a.start i ≤ t
    · have hie : ((a.start i : ℝ) ≤ t) := hi
      have hnon : (0 : ℝ) ≤ a.start i := (a.start i).coe_nonneg
      simp only [min_eq_right hi,ite_eq_left hi,itoSourceTimeAtom,Set.indicator,
        mem_prod,mem_univ,and_true,mem_Ioc,NNReal.coe_min,le_min_iff]
      by_cases hlow : (a.start i : ℝ) < p.1
      · have hp : 0 < p.1 := hnon.trans_lt hlow
        by_cases ht : p.1 ≤ (t : ℝ) <;> by_cases hv : p.1 ≤ (a.stop i : ℝ) <;>
          simp [hlow,hp,ht,hv]
      · simp [hlow]
    · have hts : t ≤ a.start i := (lt_of_not_ge hi).le
      have htv : t ≤ a.stop i := hts.trans (a.ordered i)
      have hnot : ¬ (0 < p.1 ∧ p.1 ≤ (t : ℝ)) ∨ ¬ ((a.start i : ℝ) < p.1 ∧ p.1 ≤ (a.stop i : ℝ)) := by
        by_cases ht : p.1 ≤ (t : ℝ)
        · right; intro h; exact (not_lt_of_ge (ht.trans hts)) h.1
        · left; exact fun h => ht h.2
      simp only [min_eq_left hts,min_eq_left htv,Ioc_self,mem_empty_iff_false,↓reduceIte]
      rcases hnot with ht | hv
      · simp [Set.indicator,mem_prod,mem_Ioc,ht]
      · simp [Set.indicator,mem_prod,mem_Ioc,itoSourceTimeAtom,hv]
  change (∑ i, _)=_
  simp_rw [hcell]
  by_cases hp : p ∈ Ioc (0 : ℝ) (t : ℝ) ×ˢ (univ : Set Ω)
  · simp only [Set.indicator_of_mem hp,integrand]
  · simp only [Set.indicator_of_notMem hp,Finset.sum_const_zero]

end ItoSourceIntervalFamily
end
end ProSto.Brownian
