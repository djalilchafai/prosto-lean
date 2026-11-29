import ProSto.Basics.StableLevyLocalJ1OriginalWeakLimit

/-! Finite J1 value scaling, used to compare normalized and physical-time
finite-horizon metrics. The bound is derived from the actual clock costs. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1Scale (c : ℝ) (x : StableLevyJ1Path) : StableLevyJ1Path :=
  ⟨fun t => c*x.val t,IsCadlag.const.continuous_comp₂ x.cadlag continuous_mul⟩

theorem stableLevyJ1Scale_edist_bound (c : ℝ) (x y : StableLevyJ1Path) :
    edist (stableLevyJ1Scale c x) (stableLevyJ1Scale c y) ≤ ENNReal.ofReal (max 1 |c|)*edist x y := by
  change stableLevyJ1EDist _ _ ≤ ENNReal.ofReal (max 1 |c|)*stableLevyJ1EDist _ _
  simp only [stableLevyJ1EDist]
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro σ
  apply (stableLevyJ1EDist_le_cost _ _ σ).trans
  unfold stableLevyJ1Cost
  rw [mul_max]
  apply max_le_max
  · calc stableLevyJ1TimeError σ = 1*stableLevyJ1TimeError σ := (one_mul _).symm
         _ ≤ ENNReal.ofReal (max 1 |c|)*stableLevyJ1TimeError σ :=
           mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (le_max_left 1 |c|)) le_rfl
  · apply iSup_le
    intro t
    change edist (c*x.val (σ t)) (c*y.val t) ≤ _
    have he : edist (c*x.val (σ t)) (c*y.val t) = ENNReal.ofReal |c| *edist (x.val (σ t)) (y.val t) := by
      rw [edist_dist,edist_dist,Real.dist_eq,← mul_sub,abs_mul,ENNReal.ofReal_mul (abs_nonneg c)]
      rw [Real.dist_eq]
    rw [he]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 |c|)) (le_iSup (fun v => edist (x.val (σ v)) (y.val v)) t)

theorem stableLevyJ1Scale_dist_bound (c : ℝ) (x y : StableLevyJ1Path) :
    dist (stableLevyJ1Scale c x) (stableLevyJ1Scale c y) ≤ max 1 |c| *dist x y := by
  have hh := ENNReal.toReal_mono (show ENNReal.ofReal (max 1 |c|)*edist x y ≠ ⊤ by finiteness)
    (stableLevyJ1Scale_edist_bound c x y)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)),edist_dist,ENNReal.toReal_ofReal dist_nonneg] using hh

end ProSto.Basics
