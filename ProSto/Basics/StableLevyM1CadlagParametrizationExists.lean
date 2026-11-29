import ProSto.Basics.StableLevyM1FiniteApproximationData

/-! Every actual real cadlag path on [0,1] has a genuine ordered,
continuous onto completed-graph parametrization. Finite uniform
approximations, their actual common knot clock, and the uniform bound on
left values derive existence; no graph-parametrization contract is an
input. This is a prerequisite, not an M1 trajectory limit theorem. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def StableLevyM1ApproximationData.path {x : StableLevyJ1Path} (d : StableLevyM1ApproximationData x) (n : ℕ) : StableLevyJ1Path :=
  stableLevyM1FinitePath (x.val 0)
    (fun i : Fin (stableLevyFiniteCutCount (d.cuts n)) => stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ)
    (fun i => x.val (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.succ)-
      x.val (stableLevyFiniteCutTime (d.cuts n) (d.zero_mem n) i.castSucc))

theorem StableLevyM1ApproximationData.path_apply {x : StableLevyJ1Path} (d : StableLevyM1ApproximationData x)
    (n : ℕ) (t : StableLevyJ1Time) :
    (d.path n).val t = x.val (stableLevyFiniteCutFloor (d.cuts n) (d.zero_mem n) t) :=
  (stableLevyFiniteStep_jump_representation (d.cuts n) (d.zero_mem n) x.val t).symm

theorem stableLevyM1FinitePath_no_jump_of_clock_flat {ι : Type*} [Fintype ι]
    (u : ℕ → ℝ≥0) (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ)
    (hr0 : ∀ i,0 < r i) (hr : ∀ i,∃ j,u j = stableLevyM1UnitNNReal (r i))
    (t : StableLevyJ1Time)
    (hwidth : ¬stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)) :
    stableLevyM1LeftValue (stableLevyM1FinitePath c r z) t = (stableLevyM1FinitePath c r z).val t := by
  have hneq (i : ι) : r i ≠ t := by
    intro he
    obtain ⟨j,hj⟩ := hr i
    rw [he] at hj
    exact hwidth (hj ▸ stableLevyM1Clock_listed_strict u j)
  rw [stableLevyM1FinitePath_left_value c r z hr0]
  change c+∑ i,z i*(if r i < t then 1 else 0) = c+∑ i,z i*stableLevyJ1CutJump (r i) t
  apply congrArg (c+·)
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_or_gt_of_ne (hneq i) with hit | hit
  · simp only [ite_eq_left hit,stableLevyJ1CutJump,ite_eq_right (not_lt.mpr hit.le)]
  · simp only [ite_eq_right (not_lt.mpr hit.le),stableLevyJ1CutJump,ite_eq_left hit]

theorem stableLevyM1Parametrization_nonempty (x : StableLevyJ1Path) : Nonempty (StableLevyM1Parametrization x) := by
  obtain ⟨d⟩ := stableLevyM1ApproximationData_nonempty x
  obtain ⟨u,hu0,hu1,hcover⟩ := d.clock_exists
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
  exact ⟨⟨stableLevyM1GraphCurve x u,hcont,stableLevyM1GraphCurve_mono x u hu0 hu1,
    stableLevyM1GraphCurve_surjective_of_jump_clock x u hu0 hu1 hjump⟩⟩

end ProSto.Basics
