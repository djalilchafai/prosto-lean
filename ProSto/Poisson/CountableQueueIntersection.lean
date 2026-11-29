import ProSto.Poisson.CountableExponentialClockTails

/-!
# Countable queue intersections

Source: the infinite-product passage in the proof of Lemma `exp-compet`,
`ch-poisson.tex`, lines 1853–1867. This module identifies the decreasing
product of queue indicators with the indicator of the countable intersection.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Poisson

noncomputable def queueIntersectionIndicator {Ω : Type*}
    (V : ℕ → Ω → ℝ) (t : ℝ) : Ω → ℝ := by
  classical
  exact fun ω => if ∀ i, t < V i ω then 1 else 0

/-- The limit of finite products of indicators `1_{V_i > t}` is the indicator
of the event that every clock exceeds `t`. -/
theorem queue_indicator_product_eq_intersection
    {Ω : Type*} (V : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    (⨅ n, independentProductPartial
        (fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)) n ω) =
      queueIntersectionIndicator V t ω := by
  classical
  let Y : ℕ → Ω → ℝ := fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)
  have h01 (i : ℕ) : Y i ω = 0 ∨ Y i ω = 1 := by
    simp only [Y, Set.indicator_apply]
    split_ifs <;> norm_num
  have hprod01 (n : ℕ) : independentProductPartial Y n ω = 0 ∨
      independentProductPartial Y n ω = 1 := by
    simp only [independentProductPartial]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      rcases ih with h | h <;> rcases h01 n with h' | h' <;> simp [h, h']
  by_cases hall : ∀ i, t < V i ω
  · have hone (n : ℕ) : independentProductPartial Y n ω = 1 := by
      simp [independentProductPartial, Y, Set.indicator_apply, hall]
    have hbdd : BddBelow (Set.range fun n => independentProductPartial Y n ω) :=
      ⟨0, by rintro x ⟨n, rfl⟩; simp [hone]⟩
    have hiInf : (⨅ n, independentProductPartial Y n ω) = 1 := by
      apply le_antisymm
      · exact ciInf_le_of_le hbdd 0 (by simp [hone])
      · apply le_ciInf_iff hbdd |>.2
        intro n
        simp [hone]
    simpa [queueIntersectionIndicator, hall, Y] using hiInf
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    have hzero (n : ℕ) (hjn : j < n) : independentProductPartial Y n ω = 0 := by
      simp only [independentProductPartial]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hjn)
      simp [Y, Set.indicator_apply, hj]
    have hbdd : BddBelow (Set.range fun n => independentProductPartial Y n ω) :=
      ⟨0, by rintro x ⟨n, rfl⟩; rcases hprod01 n with h | h <;> simp [h]⟩
    have hiInf : (⨅ n, independentProductPartial Y n ω) = 0 := by
      apply le_antisymm
      · exact ciInf_le_of_le hbdd (j + 1) (by rw [hzero _ (by omega)])
      · apply le_ciInf_iff hbdd |>.2
        intro n
        rcases hprod01 n with h | h
        · simp [h]
        · rw [h]
          norm_num
    have hnot : ¬ ∀ i, t < V i ω := hall
    simpa [queueIntersectionIndicator, hnot, Y] using hiInf

/-- The product-limit integral is the real probability of the countable
intersection of the queue events. -/
theorem integral_queue_product_eq_intersection_real
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i)) (t : ℝ) :
    ∫ ω, (⨅ n, independentProductPartial
        (fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)) n ω) ∂μ =
      μ.real (⋂ i, {ω | t < V i ω}) := by
  have hEq (ω : Ω) : (⨅ n, independentProductPartial
      (fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)) n ω) =
      queueIntersectionIndicator V t ω := queue_indicator_product_eq_intersection V t ω
  have hfun : queueIntersectionIndicator V t =
      (⋂ i, {ω | t < V i ω}).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    classical
    simp [queueIntersectionIndicator, Set.indicator_apply, mem_iInter]
  have hset : MeasurableSet (⋂ i, {ω | t < V i ω}) := by
    apply MeasurableSet.iInter
    intro i
    exact (hV i) measurableSet_Ioi
  calc
    ∫ ω, (⨅ n, independentProductPartial
        (fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)) n ω) ∂μ =
      ∫ ω, queueIntersectionIndicator V t ω ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hEq ω
    _ = μ.real (⋂ i, {ω | t < V i ω}) := by
      rw [hfun]
      change ∫ ω, (⋂ i, {ω | t < V i ω}).indicator (1 : Ω → ℝ) ω ∂μ = _
      exact integral_indicator_one hset

end ProSto.Poisson
