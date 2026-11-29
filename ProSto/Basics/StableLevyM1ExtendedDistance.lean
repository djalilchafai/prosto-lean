import ProSto.Basics.StableLevyM1ParametrizationEquivalence

/-! The genuine infimum over continuous nondecreasing onto ordered
completed-graph parametrizations. The triangle inequality is derived by
actual alignment of the two middle parametrizations. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1ParametricCost {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1Parametrization y) : ℝ≥0∞ :=
  ⨆ t : StableLevyJ1Time,edist (p.curve t).val (q.curve t).val

def stableLevyM1EDist (x y : StableLevyJ1Path) : ℝ≥0∞ :=
  ⨅ p : StableLevyM1Parametrization x,⨅ q : StableLevyM1Parametrization y,stableLevyM1ParametricCost p q

theorem stableLevyM1EDist_le_cost {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1Parametrization y) :
    stableLevyM1EDist x y ≤ stableLevyM1ParametricCost p q :=
  (iInf_le _ p).trans (iInf_le _ q)

theorem stableLevyM1ParametricCost_eval_le {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1Parametrization y) (t : StableLevyJ1Time) :
    edist (p.curve t).val (q.curve t).val ≤ stableLevyM1ParametricCost p q := le_iSup (fun s => edist (p.curve s).val (q.curve s).val) t

theorem stableLevyM1EDist_self (x : StableLevyJ1Path) : stableLevyM1EDist x x = 0 := by
  obtain ⟨p⟩ := stableLevyM1Parametrization_nonempty x
  apply le_antisymm _ bot_le
  exact (stableLevyM1EDist_le_cost p p).trans_eq (by simp [stableLevyM1ParametricCost])

theorem stableLevyM1ParametricCost_comm {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1Parametrization y) :
    stableLevyM1ParametricCost p q = stableLevyM1ParametricCost q p := by
  apply iSup_congr
  intro t
  exact edist_comm _ _

theorem stableLevyM1EDist_comm (x y : StableLevyJ1Path) : stableLevyM1EDist x y = stableLevyM1EDist y x := by
  unfold stableLevyM1EDist
  calc
    _ = ⨅ q : StableLevyM1Parametrization y,⨅ p : StableLevyM1Parametrization x,stableLevyM1ParametricCost p q := iInf_comm
    _ = _ := by
      apply iInf_congr
      intro q
      apply iInf_congr
      intro p
      exact stableLevyM1ParametricCost_comm p q

theorem stableLevyM1EDist_le_middle_costs {x y z : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q r : StableLevyM1Parametrization y)
    (s : StableLevyM1Parametrization z) :
    stableLevyM1EDist x z ≤ stableLevyM1ParametricCost p q+stableLevyM1ParametricCost r s := by
  let ε : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hb (n : ℕ) : stableLevyM1EDist x z ≤
      stableLevyM1ParametricCost p q+ENNReal.ofReal (ε n)+stableLevyM1ParametricCost r s := by
    obtain ⟨σ,hσ⟩ := q.uniform_alignment r (ε n) (by dsimp [ε];positivity)
    apply (stableLevyM1EDist_le_cost (p.reparametrize σ) s).trans
    apply iSup_le
    intro t
    change edist (p.curve (σ t)).val (s.curve t).val ≤ _
    have hmid : edist (q.curve (σ t)).val (r.curve t).val ≤ ENNReal.ofReal (ε n) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hσ t).le
    calc
      _ ≤ edist (p.curve (σ t)).val (q.curve (σ t)).val+
          edist (q.curve (σ t)).val (s.curve t).val := edist_triangle _ _ _
      _ ≤ stableLevyM1ParametricCost p q+
          (edist (q.curve (σ t)).val (r.curve t).val+edist (r.curve t).val (s.curve t).val) :=
        add_le_add (stableLevyM1ParametricCost_eval_le p q _) (edist_triangle _ _ _)
      _ ≤ stableLevyM1ParametricCost p q+(ENNReal.ofReal (ε n)+stableLevyM1ParametricCost r s) :=
        add_le_add le_rfl (add_le_add hmid (stableLevyM1ParametricCost_eval_le r s _))
      _ = _ := (add_assoc _ _ _).symm
  have hε : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := ge_of_tendsto' ((tendsto_const_nhds.add hε).add_const (stableLevyM1ParametricCost r s)) hb
  simpa only [add_zero] using hh

theorem stableLevyM1EDist_triangle (x y z : StableLevyJ1Path) :
    stableLevyM1EDist x z ≤ stableLevyM1EDist x y+stableLevyM1EDist y z := by
  calc
    stableLevyM1EDist x z ≤ ⨅ p : StableLevyM1Parametrization x,⨅ q : StableLevyM1Parametrization y,
        ⨅ r : StableLevyM1Parametrization y,⨅ s : StableLevyM1Parametrization z,
          stableLevyM1ParametricCost p q+stableLevyM1ParametricCost r s := by
      apply le_iInf
      intro p
      apply le_iInf
      intro q
      apply le_iInf
      intro r
      apply le_iInf
      intro s
      exact stableLevyM1EDist_le_middle_costs p q r s
    _ = _ := by
      simp_rw [← ENNReal.add_iInf]
      simp_rw [← ENNReal.iInf_add]
      rfl

end ProSto.Basics
