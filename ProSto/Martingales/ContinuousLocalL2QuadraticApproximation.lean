import ProSto.Martingales.ContinuousLocalL2GridEnergy
import ProSto.Martingales.ContinuousLocalOriginalQVApproximation
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Actual finite source quadratic expectations and genuine L1 integrability
of any actual QV clock in the true-L2 martingale domain. The latter follows
from the source mesh limit and Fatou, not a clock-moment contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_l2_strictQuadratic_moment (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) {T : ℝ≥0} (δ : IntervalPartition 0 (T : ℝ)) :
    Integrable (brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ) P ∧
      (∫ ω, brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ ω ∂P)=
        (∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P) := by
  have he : brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ=
      continuousLocal_gridQuadraticSum M (continuousLocal_strictPartitionGrid δ) δ.numSteps := by
    funext ω
    unfold brownianPartitionQuadraticVariation continuousLocal_gridQuadraticSum
    simp only [continuousLocal_strictPartitionGrid,sq_abs]
  rw [he]
  refine ⟨continuousLocal_l2_gridQuadratic_integrable h2 _ _,?_⟩
  rw [continuousLocal_l2_gridQuadratic_expectation hM h2 _ (continuousLocal_strictPartitionGrid_mono δ),
    continuousLocal_strictPartitionGrid_last,continuousLocal_strictPartitionGrid_zero]

 theorem continuousLocal_l2_originalQVApprox_moment (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) (n : ℕ) :
    Integrable (continuousLocal_originalQVApprox M T n) P ∧
      (∫ ω, continuousLocal_originalQVApprox M T n ω ∂P)=
        (∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P) := by
  classical
  by_cases hT : T=0
  · subst T
    simp only [continuousLocal_originalQVApprox_zero,Pi.zero_apply,integral_zero,sub_self]
    exact ⟨integrable_zero Ω ℝ P,trivial⟩
  · simpa only [continuousLocal_originalQVApprox,dite_eq_right hT] using
      continuousLocal_l2_strictQuadratic_moment hM h2
        (bmvarUniformPartition 0 (T : ℝ) (by exact_mod_cast pos_iff_ne_zero.mpr hT) n)

 lemma continuousLocal_originalQVApprox_nonnegative (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ continuousLocal_originalQVApprox M T n ω := by
  classical
  by_cases hT : T=0
  · subst T
    simp only [continuousLocal_originalQVApprox_zero,Pi.zero_apply,le_refl]
  · simp only [continuousLocal_originalQVApprox,dite_eq_right hT,brownianPartitionQuadraticVariation]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

 theorem continuousLocal_l2_originalQVApprox_one_bound (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) (n : ℕ) :
    eLpNorm (continuousLocal_originalQVApprox M T n) 1 P ≤
      ENNReal.ofReal (∫ ω, (M T ω)^2 ∂P) := by
  obtain ⟨hi,he⟩ := continuousLocal_l2_originalQVApprox_moment hM h2 T n
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  have hn : (fun ω => ‖continuousLocal_originalQVApprox M T n ω‖ₑ)=
      (fun ω => ENNReal.ofReal (continuousLocal_originalQVApprox M T n ω)) := by
    funext ω
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (continuousLocal_originalQVApprox_nonnegative T n ω)]
  rw [hn,← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (continuousLocal_originalQVApprox_nonnegative T n)),he]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (integral_nonneg (fun ω => sq_nonneg (M 0 ω))))

 theorem continuousLocal_true_l2_actualQV_integrable (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) (T : ℝ≥0) : Integrable (A T) P := by
  obtain ⟨u,hu,hl⟩ := (continuousLocal_originalQVApprox_tendstoInMeasure hA T).exists_seq_tendsto_ae
  have hg : AEStronglyMeasurable (A T) P := ((hA.adapted T).mono (F.le T)).aestronglyMeasurable
  have hf (n : ℕ) : AEStronglyMeasurable (continuousLocal_originalQVApprox M T (u n)) P :=
    (continuousLocal_l2_originalQVApprox_moment hM h2 T (u n)).1.aestronglyMeasurable
  have hb : eLpNorm (A T) 1 P ≤ ENNReal.ofReal (∫ ω, (M T ω)^2 ∂P) :=
    Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall (fun n => continuousLocal_l2_originalQVApprox_one_bound hM h2 T (u n))) hf hg hl
  exact (show MemLp (A T) 1 P from hb.trans_lt ENNReal.ofReal_lt_top).integrable le_rfl

end
end ProSto.Martingales
