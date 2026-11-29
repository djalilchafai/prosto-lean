import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries

/-! A finite first-visit decomposition for planar Gaussian observations. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Brownian

def planarHarmonic (N : ℕ) : ℝ := ∑ j ∈ Finset.range N, 1/(j+1 : ℝ)

theorem planarHarmonic_tendsto : Tendsto planarHarmonic atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).mp
  simpa only [Nat.cast_add,Nat.cast_one] using
    (mt (summable_nat_add_iff 1 (f := fun n : ℕ => 1/(n : ℝ))).mp Real.not_summable_one_div_natCast)

private theorem planar_disjointed_measurable {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hm : ∀ k, MeasurableSet (A k)) (k : ℕ) : MeasurableSet (disjointed A k) := by
  rw [disjointed_eq_inter_compl]
  exact (hm k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)

private theorem planar_row_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) (k N : ℕ) (c : ℝ)
    (hu : ∀ j, P.real (disjointed A k ∩ A (k+(j+1))) ≤ P.real (disjointed A k)*(c/(j+1:ℝ))) :
    ∑ n ∈ Finset.range N, P.real (disjointed A k ∩ A n) ≤
      P.real (disjointed A k)*(1+c*planarHarmonic N) := by
  let f := fun n => P.real (disjointed A k ∩ A n)
  have hcut : ∑ n ∈ Finset.range k, f n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hh : disjointed A k ∩ A i = ∅ := by
      rw [disjointed_eq_inter_compl]
      ext ω
      simp only [mem_inter_iff,mem_iInter,mem_compl_iff,mem_empty_iff_false,iff_false,not_and]
      exact fun h => h.2 i (Finset.mem_range.mp hi)
    simp [f,hh]
  have hle : ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range ((k+1)+N), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => measureReal_nonneg)
  have hk : f k ≤ P.real (disjointed A k) := measureReal_mono inter_subset_left
  change ∑ n ∈ Finset.range N, f n ≤ _
  calc
    _ ≤ _ := hle
    _ = f k + ∑ j ∈ Finset.range N, f (k+(j+1)) := by
      rw [Finset.sum_range_add,Finset.sum_range_succ,hcut,zero_add]
      simp only [Nat.add_right_comm,←Nat.add_assoc]
    _ ≤ P.real (disjointed A k) + ∑ j ∈ Finset.range N, P.real (disjointed A k)*(c/(j+1:ℝ)) :=
      add_le_add hk (Finset.sum_le_sum (fun j _ => hu j))
    _ = _ := by simp only [planarHarmonic,Finset.mul_sum,mul_add,mul_one,div_eq_mul_inv,one_mul,mul_assoc]

theorem planar_first_visit_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) (hm : ∀ k, MeasurableSet (A k))
    (c : ℝ) (hc : 0≤c) (N : ℕ)
    (hu : ∀ k j, P.real (disjointed A k ∩ A (k+(j+1))) ≤ P.real (disjointed A k)*(c/(j+1:ℝ))) :
    ∑ n ∈ Finset.range N, P.real (A n) ≤ P.real (⋃ n, A n)*(1+c*planarHarmonic N) := by
  classical
  have hpart (n : ℕ) (hn : n<N) :
      P.real (A n) = ∑ k ∈ Finset.range N, P.real (disjointed A k ∩ A n) := by
    have he : A n = ⋃ k ∈ Finset.range N, disjointed A k ∩ A n := by
      ext ω
      simp only [mem_iUnion,exists_prop,mem_inter_iff]
      constructor
      · intro h
        have h' : ω ∈ ⋃ k ∈ Finset.range (n+1), disjointed A k := by
          rw [biUnion_range_succ_disjointed]
          exact (le_partialSups A n) h
        obtain ⟨k,hk,hkω⟩ := Set.mem_iUnion₂.mp h'
        exact ⟨k,Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),hkω,h⟩
      · rintro ⟨k,hk,hω,ha⟩
        exact ha
    apply (congrArg P.real he).trans
    apply measureReal_biUnion_finset
    · intro i hi j hj hne
      exact ((disjoint_disjointed A hne).mono inter_subset_left inter_subset_left)
    · exact fun k _ => (planar_disjointed_measurable hm k).inter (hm n)
    · exact fun k _ => measure_ne_top _ _
  have hs : ∑ k ∈ Finset.range N, P.real (disjointed A k) ≤ P.real (⋃ n, A n) := by
    rw [←measureReal_biUnion_finset ((disjoint_disjointed A).set_pairwise _) (fun k _ => planar_disjointed_measurable hm k)]
    exact measureReal_mono (fun ω hw => by
      obtain ⟨k,_,hk⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_iUnion_of_mem k (disjointed_subset A k hk))
  calc
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, P.real (disjointed A k ∩ A n) :=
      Finset.sum_congr rfl fun n hn => hpart n (Finset.mem_range.mp hn)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range N, P.real (disjointed A k)*(1+c*planarHarmonic N) :=
      Finset.sum_le_sum (fun k _ => planar_row_upper P A k N c (hu k))
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      have hn : 0 ≤ planarHarmonic N := Finset.sum_nonneg fun j _ => by positivity
      exact mul_le_mul_of_nonneg_right hs (by positivity)

end ProSto.Brownian
