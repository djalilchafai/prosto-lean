import ProSto.Gaussian.GvecProbabilityVarianceBound

/-! Source ch-brownien.tex:1429, probability-only Gaussian convergence.
Bound actual means from a fixed high-probability bounded set, convergence in
probability, and the variance bound, by Chebyshev and a union bound. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

theorem gvecProbability_small_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Ω → ℝ) (hy : Measurable y) :
    ∃ M : ℝ, 0 < M ∧ P {ω | M < |y ω|} ≤ (1/4 : ℝ≥0∞) := by
  let A (n : ℕ) := {ω | (n : ℝ) ≤ |y ω|}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const hy.abs
  have hanti : Antitone A := by
    intro n m hnm ω hω
    change (m : ℝ) ≤ |y ω| at hω
    change (n : ℝ) ≤ |y ω|
    exact (Nat.cast_le.mpr hnm).trans hω
  have hi : (⋂ n, A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, A] at hω
    obtain ⟨n, hn⟩ := exists_nat_gt |y ω|
    exact hn.not_ge (hω n)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hA n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  rw [hi, measure_empty] at ht
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp ht) (1/4) (by norm_num)
  refine ⟨(N : ℝ)+1, by positivity, ?_⟩
  apply le_trans (measure_mono (show {ω | (N : ℝ)+1 < |y ω|} ⊆ A N from ?_)) (hN N le_rfl)
  intro ω hω
  change (N : ℝ)+1 < |y ω| at hω
  change (N : ℝ) ≤ |y ω|
  linarith

theorem gvecProbability_mean_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (y : Ω → ℝ)
    (hY : ∀ n, HasGaussianLaw (Y n) P) (hy : Measurable y)
    (hc : TendstoInMeasure P Y atTop y) :
    ∃ M : ℝ, ∀ n, |∫ ω, Y n ω ∂P| ≤ M := by
  obtain ⟨V, hV⟩ := gvecProbability_variance_bounded Y y hY hy hc
  have hV0 : 0 ≤ V := (variance_nonneg (Y 0) P).trans (hV 0)
  let c := 4*(V+1)
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hcheb (n : ℕ) : P {ω | c ≤ |Y n ω - ∫ z, Y n z ∂P|} ≤ (1/4 : ℝ≥0∞) := by
    apply (meas_ge_le_variance_div_sq (hY n).memLp_two hc0).trans
    have hb : Var[Y n; P] / c^2 ≤ (1/4 : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos hc0)).mpr
      dsimp [c]
      nlinarith [hV n, sq_nonneg V]
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]; norm_num)
  obtain ⟨R, hR, htail⟩ := gvecProbability_small_tail P y hy
  have hprob := (tendstoInMeasure_iff_norm.mp hc) 1 (by norm_num)
  have he : ∀ᶠ n in atTop, P {ω | 1 ≤ |Y n ω-y ω|} ≤ (1/4 : ℝ≥0∞) := by
    have he := hprob.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1/4))
    filter_upwards [he] with n hn
    simpa only [Real.norm_eq_abs] using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hm (n : ℕ) (hn : N ≤ n) : |∫ ω, Y n ω ∂P| ≤ R+1+c := by
    let A := {ω | R < |y ω|}
    let B := {ω | 1 ≤ |Y n ω-y ω|}
    let C := {ω | c ≤ |Y n ω-∫ z, Y n z ∂P|}
    have hu : P (A ∪ B ∪ C) < 1 := by
      calc
        P (A ∪ B ∪ C) ≤ P A + P B + P C :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ (1/4 : ℝ≥0∞)+(1/4)+(1/4) := add_le_add (add_le_add htail (hN n hn)) (hcheb n)
        _ < 1 := by
          rw [← ENNReal.add_div, ← ENNReal.add_div]
          exact (ENNReal.div_lt_iff (by norm_num) (by norm_num)).mpr (by norm_num)
    have hex : ∃ ω, ω ∉ A ∪ B ∪ C := by
      by_contra! h
      have hset : A ∪ B ∪ C = Set.univ := Set.eq_univ_iff_forall.mpr h
      rw [hset, measure_univ] at hu
      exact hu.false
    obtain ⟨ω, hω⟩ := hex
    have h1 : |y ω| ≤ R := le_of_not_gt (fun h => hω (Or.inl (Or.inl h)))
    have h2 : |Y n ω-y ω| < 1 := lt_of_not_ge (fun h => hω (Or.inl (Or.inr h)))
    have h3 : |Y n ω-∫ z, Y n z ∂P| < c := lt_of_not_ge (fun h => hω (Or.inr h))
    have h4 := abs_sub_le (Y n ω) (y ω) (0 : ℝ)
    have h5 := abs_sub_le (∫ z, Y n z ∂P) (Y n ω) (0 : ℝ)
    simp only [sub_zero] at h4 h5
    rw [abs_sub_comm (∫ z, Y n z ∂P)] at h5
    linarith
  refine ⟨max (R+1+c) (∑ i ∈ Finset.range N, |∫ ω, Y i ω ∂P|), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hm n hn).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun i _ => abs_nonneg (∫ ω, Y i ω ∂P))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans (le_max_right _ _)

end ProSto.Gaussian
