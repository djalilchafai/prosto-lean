import ProSto.Basics.StableLevyMovingIncrementNegligible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite coordinate convergence in probability gives actual Euclidean
vector convergence, including an empty coordinate type. The proof uses
a finite union bound and the genuine Euclidean norm, with no moments. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_euclidean_norm_le_sum {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ ∑ i, ‖z i‖ := by
  have hs : 0 ≤ ∑ i, ‖z i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsq : ‖z‖^2 ≤ (∑ i, ‖z i‖)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [norm_nonneg z]

theorem stableLevy_finite_vector_inMeasure_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (U : ι → ℕ → Ω → ℝ)
    (hU : ∀ i, TendstoInMeasure P (U i) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => toLp 2 (fun i => U i n ω)) atTop (fun _ => 0) := by
  classical
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  let δ := ε/((Fintype.card ι : ℝ)+1)
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsum : Tendsto (fun n => ∑ i, P.real {ω | δ ≤ ‖U i n ω‖}) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∑ i, P.real {ω | δ ≤ ‖U i n ω‖}) atTop
        (𝓝 (∑ _i : ι, (0 : ℝ))) := tendsto_finsetSum Finset.univ
      (fun i _ => by simpa only [Pi.zero_apply,sub_zero] using
        (tendstoInMeasure_iff_measureReal_norm.mp (hU i) δ hδ))
    have hz : (∑ _i : ι, (0 : ℝ)) = 0 := Finset.sum_eq_zero (fun _ _ => rfl)
    rwa [hz] at ht
  simp only [sub_zero]
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hsum
  intro n
  apply (measureReal_mono (s₂ := ⋃ i, {ω | δ ≤ ‖U i n ω‖}) _).trans (measureReal_iUnion_fintype_le _)
  intro ω hω
  by_contra hc
  have hall : ∀ i, ‖U i n ω‖ < δ := by
    simpa only [mem_iUnion,mem_ofPred_eq,not_exists,not_le] using hc
  have hnorm : ‖toLp 2 (fun i => U i n ω)‖ ≤ (Fintype.card ι : ℝ)*δ := by
    apply (stableLevy_euclidean_norm_le_sum _).trans
    simpa only [PiLp.toLp_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hall i).le)
  have hδeq : δ*((Fintype.card ι : ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hδlt : (Fintype.card ι : ℝ)*δ < ε := by nlinarith
  exact (not_lt_of_ge hω) (hnorm.trans_lt hδlt)

end ProSto.Basics
