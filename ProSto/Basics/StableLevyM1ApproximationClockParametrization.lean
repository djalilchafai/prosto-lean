import ProSto.Basics.StableLevyM1PathSpace

/-! Parametrization with a prescribed actual common clock, when that
clock covers the derived approximation knots. All continuity and jump
coverage properties are derived from the approximation bounds. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def StableLevyM1ApproximationData.parametrization {x : StableLevyJ1Path}
    (d : StableLevyM1ApproximationData x) (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ n (i : Fin (stableLevyFiniteCutCount (d.cuts n))),
      ∃ j,u j = stableLevyM1UnitNNReal (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ)) :
    StableLevyM1Parametrization x := by
  have hb (n : ℕ) (t : StableLevyJ1Time) : dist ((d.path n).val t) (x.val t) ≤ 1/((n : ℝ)+1) := by
    rw [d.path_apply]
    exact d.bound n t
  have hc (n : ℕ) : Continuous (fun s => (stableLevyM1GraphCurve (d.path n) u s).val) :=
    stableLevyM1FiniteGraphCurve_continuous u hu0 hu1 _ _ _
      (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) (hcover n)
  have hε : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont := stableLevyM1GraphCurve_continuous_of_uniform_approximation x d.path _ hε hb u hu0 hu1 hc
  have hjump (t : StableLevyJ1Time)
      (hwidth : ¬stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)) :
      stableLevyM1LeftValue x t = x.val t := by
    have hleft (n : ℕ) : stableLevyM1LeftValue (d.path n) t = (d.path n).val t :=
      stableLevyM1FinitePath_no_jump_of_clock_flat u _ _ _
        (fun i => stableLevyM1FiniteCut_successor_pos _ _ i) (hcover n) t hwidth
    have hdist (n : ℕ) : dist (stableLevyM1LeftValue x t) (x.val t) ≤ 2*(1/((n : ℝ)+1)) := by
      have hl := stableLevyM1LeftValue_dist_bound (d.path n) x _ (hb n) t
      rw [hleft n,dist_comm] at hl
      have ht := dist_triangle (stableLevyM1LeftValue x t) ((d.path n).val t) (x.val t)
      linarith [hb n t]
    have hh := ge_of_tendsto' (hε.const_mul 2) hdist
    simp only [mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  exact ⟨stableLevyM1GraphCurve x u,hcont,stableLevyM1GraphCurve_mono x u hu0 hu1,
    stableLevyM1GraphCurve_surjective_of_jump_clock x u hu0 hu1 hjump⟩

theorem StableLevyM1ApproximationData.parametrization_curve {x : StableLevyJ1Path}
    (d : StableLevyM1ApproximationData x) (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (hcover : ∀ n (i : Fin (stableLevyFiniteCutCount (d.cuts n))),
      ∃ j,u j = stableLevyM1UnitNNReal (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ)) :
    (d.parametrization u hu0 hu1 hcover).curve = stableLevyM1GraphCurve x u := rfl

end ProSto.Basics
