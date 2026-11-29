import ProSto.Basics.IidRealLILIntervalExitLaw

/-! The actual truncated exit-clock identity from `B_t²-t` and bounded
optional stopping. Neither a mean holding-time nor an integrability contract
is supplied. The untruncated expected duration is a subsequent limit step.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILIntervalExitCutoff {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  min (iidRealLILIntervalExit B a b ω) ((n : ℝ≥0) : ℝ≥0∞)

theorem iidRealLILIntervalExitCutoff_clock_identity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => ((iidRealLILIntervalExitCutoff B a b n ω).toNNReal : ℝ)) P ∧
      Integrable (fun ω => (B (iidRealLILIntervalExitCutoff B a b n ω).toNNReal ω)^2) P ∧
      (∫ ω, ((iidRealLILIntervalExitCutoff B a b n ω).toNNReal : ℝ) ∂P) =
        ∫ ω, (B (iidRealLILIntervalExitCutoff B a b n ω).toNNReal ω)^2 ∂P := by
  let F := scalarBrownianNaturalFiltration B hm
  let G := brownianNullAugmentedFiltration P F
  let Tn := iidRealLILIntervalExitCutoff B a b n
  let M : ℝ≥0 → Ω → ℝ := fun t ω => B t ω ^ 2 - t
  have hz : B 0 =ᵐ[P] fun _ => 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h02 : MemLp (B 0) 2 P := (memLp_congr_ae hz).mpr (memLp_const (0 : ℝ))
  have hbase : Martingale M F P := by
    have hh := (scalarBrownian_finOne_filtered hB hm).compensated_product_martingale
      (0 : Fin 1) (0 : Fin 1) h02 h02
    simpa only [M, sq, ite_true, mul_one] using hh
  have hM : Martingale M G P := brownianNullAugmentedFiltration_martingale P F M hbase
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hB.cont] with ω hc
    dsimp [M]
    fun_prop
  have hT := iidRealLILIntervalExit_isStoppingTime P G
    (brownianNullAugmentedFiltration_complete P F) B
    (fun t => (bmprop_natural_adapted B hm t).mono
      (brownianNullAugmentedFiltration_base_le P F t) le_rfl) hB.cont a b
  have hnstop : IsStoppingTime G Tn := hT.min (isStoppingTime_const G (n : ℝ≥0))
  have hopt := continuousBoundedStopping_integral P G M hM hMc
    Tn hnstop (n : ℝ≥0) (fun _ => min_le_right _ _)
  have hsample : AEStronglyMeasurable (fun ω => B (Tn ω).toNNReal ω) P := by
    have h0 : Integrable (B 0) P := (integrable_const (0 : ℝ)).congr hz.symm
    have hBM : Martingale B G P := brownianNullAugmentedFiltration_martingale P F B
      ((scalarBrownian_finOne_filtered hB hm).coordinate_martingale (0 : Fin 1) h0)
    exact (continuousBoundedStopping_integral P G B hBM hB.cont
      Tn hnstop (n : ℝ≥0) (fun _ => min_le_right _ _)).1.aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, ‖(B (Tn ω).toNNReal ω)^2‖ ≤ ((a : ℝ) + b)^2 := by
    filter_upwards [hB.cont, hz] with ω hc hzero
    have hf : Tn ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have ht : (((Tn ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ iidRealLILIntervalExit B a b ω := by
      rw [ENNReal.coe_toNNReal hf]
      exact min_le_left _ _
    have hb := iidRealLILIntervalExit_bounds B a b ω hc hzero _ ht
    have ha : |B (Tn ω).toNNReal ω| ≤ (a : ℝ) + b := by
      rw [abs_le]
      constructor <;> linarith [a.property, b.property]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (B (Tn ω).toNNReal ω)]
  have hs : Integrable (fun ω => (B (Tn ω).toNNReal ω)^2) P :=
    (integrable_const (((a : ℝ) + b)^2)).mono' (hsample.pow 2) hbound
  have ht : Integrable (fun ω => ((Tn ω).toNNReal : ℝ)) P := by
    convert hs.sub hopt.1 using 1
    ext ω
    dsimp [M]
    ring
  refine ⟨ht, hs, ?_⟩
  have h0 : (∫ ω, M 0 ω ∂P) = 0 := by
    have he : M 0 =ᵐ[P] fun _ => 0 := hz.mono fun ω hω => by simp [M, hω]
    rw [integral_congr_ae he, integral_zero]
  have he : (∫ ω, (B (Tn ω).toNNReal ω)^2 ∂P) -
      (∫ ω, ((Tn ω).toNNReal : ℝ) ∂P) = 0 := by
    rw [← integral_sub hs ht]
    exact hopt.2.trans h0
  linarith

end ProSto.Basics
