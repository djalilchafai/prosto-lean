import ProSto.Basics.StableLevyM1GraphOrderTransport

/-! Positive value scaling has a derived Lipschitz bound for genuine M1,
and its parametrization change of variables is an actual equivalence. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def StableLevyM1Parametrization.valueScale {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (c : ℝ) (hc : 0 < c) :
    StableLevyM1Parametrization (stableLevyM1ValueScale c x) :=
  p.mapOrderIso (stableLevyM1GraphValueScaleOrderIso c hc x)

theorem stableLevyM1ParametricCost_valueScale {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1Parametrization y) (c : ℝ) (hc : 0 < c) :
    stableLevyM1ParametricCost (p.valueScale c hc) (q.valueScale c hc) ≤
      ENNReal.ofReal (max 1 c)*stableLevyM1ParametricCost p q := by
  apply iSup_le
  intro t
  have hpoint : edist ((p.valueScale c hc).curve t).val ((q.valueScale c hc).curve t).val ≤
      ENNReal.ofReal (max 1 c)*edist (p.curve t).val (q.curve t).val := by
    change edist ((p.curve t).val.1,c*(p.curve t).val.2) ((q.curve t).val.1,c*(q.curve t).val.2) ≤ _
    rw [Prod.edist_eq,Prod.edist_eq,mul_max]
    apply max_le_max
    · calc
        _ = 1*edist (p.curve t).val.1 (q.curve t).val.1 := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (le_max_left 1 c)) le_rfl
    · have he (a b : ℝ) : edist (c*a) (c*b) = ENNReal.ofReal c*edist a b := by
        simp only [edist_dist,Real.dist_eq]
        rw [← mul_sub,abs_mul,abs_of_pos hc,ENNReal.ofReal_mul hc.le]
      rw [he]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 c)) le_rfl
  exact hpoint.trans (mul_le_mul' le_rfl (stableLevyM1ParametricCost_eval_le p q t))

theorem stableLevyM1EDist_valueScale_bound (x y : StableLevyJ1Path) (c : ℝ) (hc : 0 < c) :
    stableLevyM1EDist (stableLevyM1ValueScale c x) (stableLevyM1ValueScale c y) ≤
      ENNReal.ofReal (max 1 c)*stableLevyM1EDist x y := by
  haveI : Nonempty (StableLevyM1Parametrization x) := stableLevyM1Parametrization_nonempty x
  haveI : Nonempty (StableLevyM1Parametrization y) := stableLevyM1Parametrization_nonempty y
  change _ ≤ ENNReal.ofReal (max 1 c)*(⨅ p : StableLevyM1Parametrization x,⨅ q : StableLevyM1Parametrization y,_)
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro p
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro q
  exact (stableLevyM1EDist_le_cost (p.valueScale c hc) (q.valueScale c hc)).trans
    (stableLevyM1ParametricCost_valueScale p q c hc)

theorem stableLevyM1_dist_valueScale_bound (x y : StableLevyJ1Path) (c : ℝ) (hc : 0 < c) :
    dist (stableLevyM1PathOfJ1 (stableLevyM1ValueScale c x)) (stableLevyM1PathOfJ1 (stableLevyM1ValueScale c y)) ≤
      max 1 c*dist (stableLevyM1PathOfJ1 x) (stableLevyM1PathOfJ1 y) := by
  change (stableLevyM1EDist (stableLevyM1ValueScale c x) (stableLevyM1ValueScale c y)).toReal ≤ max 1 c*(stableLevyM1EDist x y).toReal
  have hh := ENNReal.toReal_mono (show ENNReal.ofReal (max 1 c)*stableLevyM1EDist x y ≠ ⊤ by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (stableLevyM1EDist_lt_top x y).ne)
    (stableLevyM1EDist_valueScale_bound x y c hc)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))] using hh

theorem stableLevyM1EDist_valueScale_formula (x y : StableLevyJ1Path) (c : ℝ) (hc : 0 < c) :
    stableLevyM1EDist (stableLevyM1ValueScale c x) (stableLevyM1ValueScale c y) =
      ⨅ p : StableLevyM1Parametrization x,⨅ q : StableLevyM1Parametrization y,
        stableLevyM1ParametricCost (p.valueScale c hc) (q.valueScale c hc) := by
  symm
  apply (stableLevyM1ParametrizationOrderEquiv (stableLevyM1GraphValueScaleOrderIso c hc x)).iInf_congr
  intro p
  symm
  apply (stableLevyM1ParametrizationOrderEquiv (stableLevyM1GraphValueScaleOrderIso c hc y)).iInf_congr
  intro q
  rfl

end ProSto.Basics
