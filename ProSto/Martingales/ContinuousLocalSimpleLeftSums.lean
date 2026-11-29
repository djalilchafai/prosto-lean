import ProSto.Martingales.ContinuousLocalPastBoundedMultiplier

/-! Actual continuous-time finite left sums for a bounded true martingale.
Their martingale property and L2 membership are derived from primitive past
measurability and boundedness, without a bracket or integral-law contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_simpleLeftSum {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, M (a i) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω)

 theorem continuousLocal_simpleLeftSum_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (K : ℝ)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ K) (N : ℕ) :
    Martingale (continuousLocal_simpleLeftSum M a N) F P := by
  have hterm (i : ℕ) : Martingale (fun t ω => M (a i) ω*
      (M (min t (a (i+1))) ω-M (min t (a i)) ω)) F P := by
    have hX := (continuousSourceMartingale_deterministic_stop hM (a (i+1))).sub
      (continuousSourceMartingale_deterministic_stop hM (a i))
    apply continuousLocal_past_bounded_multiplier hX (a i) ?_ (M (a i)) (hM.stronglyMeasurable (a i)) K
      (hb.mono (fun ω hω => hω (a i)))
    intro t ht
    funext ω
    simp [min_eq_left ht,min_eq_left (ht.trans (ha (Nat.le_succ i)))]
  induction N with
  | zero =>
    convert (martingale_zero ℝ F P) using 1
    funext t ω
    simp [continuousLocal_simpleLeftSum]
  | succ N ih =>
    convert ih.add (hterm N) using 1
    funext t ω
    simp [continuousLocal_simpleLeftSum,Finset.sum_range_succ]

lemma continuousLocal_simpleLeftSum_bound {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (K : ℝ) (hK : 0 ≤ K) (ω : Ω)
    (hb : ∀ t, |M t ω| ≤ K) (t : ℝ≥0) :
    |continuousLocal_simpleLeftSum M a N t ω| ≤ (N : ℝ)*(2*K^2) := by
  unfold continuousLocal_simpleLeftSum
  calc
    _ ≤ ∑ i ∈ Finset.range N, |M (a i) ω*(M (min t (a (i+1))) ω-M (min t (a i)) ω)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, 2*K^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have hdiff : |M (min t (a (i+1))) ω-M (min t (a i)) ω| ≤ 2*K :=
        (abs_sub _ _).trans (by linarith [hb (min t (a (i+1))),hb (min t (a i))])
      have hh := mul_le_mul (hb (a i)) hdiff (abs_nonneg _) hK
      nlinarith
    _ = _ := by simp

 theorem continuousLocal_simpleLeftSum_memLp_two {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (a : ℕ → ℝ≥0) (ha : Monotone a) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ K) (N : ℕ) (t : ℝ≥0) :
    MemLp (continuousLocal_simpleLeftSum M a N t) 2 P := by
  apply MemLp.of_bound (((continuousLocal_simpleLeftSum_martingale hM a ha K hb N).stronglyMeasurable t).mono
    (F.le t)).aestronglyMeasurable ((N : ℝ)*(2*K^2))
  filter_upwards [hb] with ω hω
  simpa only [Real.norm_eq_abs] using continuousLocal_simpleLeftSum_bound M a N K hK ω
    (fun s => by simpa only [Real.norm_eq_abs] using hω s) t

end
end ProSto.Martingales
