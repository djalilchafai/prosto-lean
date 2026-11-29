import ProSto.Martingales.ContinuousLocalRoundedAnnouncingSequence

/-! Deterministic finite-window diagonal selection for actual measurable
time rows. Only row convergence and divergence of the target levels are
inputs; the selected times' divergence is derived by a summable error bound. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_stoppingWindowError {Ω : Type*} (R : ℕ → Ω → ℝ≥0∞)
    (τ : Ω → ℝ≥0∞) (n k : ℕ) : Set Ω :=
  {ω | ∃ i : Fin (n+1), R k ω < ((i.val : ℝ≥0) : ℝ≥0∞) ∧
    (((i.val+1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ τ ω}

 theorem continuousLocal_stoppingWindowError_measure_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (R : ℕ → Ω → ℝ≥0∞) (τ : Ω → ℝ≥0∞)
    (hR : ∀ k, Measurable (R k)) (hτ : Measurable τ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => R k ω) atTop (𝓝 (τ ω))) (n : ℕ) :
    Tendsto (fun k => P (continuousLocal_stoppingWindowError R τ n k)) atTop (𝓝 0) := by
  have hE (k) : MeasurableSet (continuousLocal_stoppingWindowError R τ n k) := by
    unfold continuousLocal_stoppingWindowError
    simp only [setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (measurableSet_lt (hR k) measurable_const).inter
      (measurableSet_le measurable_const hτ)
  have he : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      (ω ∈ continuousLocal_stoppingWindowError R τ n k) ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hlim] with ω hω
    have hi (i : Fin (n+1)) : ∀ᶠ k in atTop,
        ¬ (R k ω < ((i.val : ℝ≥0) : ℝ≥0∞) ∧
          (((i.val+1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ τ ω) := by
      by_cases ht : (((i.val+1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ τ ω
      · have hh : ((i.val : ℝ≥0) : ℝ≥0∞) < τ ω :=
          lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i.val) ht
        exact (hω.eventually (Ioi_mem_nhds hh)).mono (fun k hk h => (not_lt_of_gt hk) h.1)
      · exact Eventually.of_forall (fun _ h => ht h.2)
    filter_upwards [eventually_all.mpr hi] with k hk
    simp only [mem_empty_iff_false,iff_false]
    exact fun ⟨i,hi⟩ => hk i hi
  simpa only [measure_empty] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := P) atTop MeasurableSet.empty hE he

 theorem continuousLocal_stoppingDiagonalEscape_exists {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (R : ℕ → ℕ → Ω → ℝ≥0∞) (τ : ℕ → Ω → ℝ≥0∞)
    (hR : ∀ n k, Measurable (R n k)) (hτ : ∀ n, Measurable (τ n))
    (hlim : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun k => R n k ω) atTop (𝓝 (τ n ω)))
    (hEscape : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : ℝ≥0∞) ≤ τ n ω) :
    ∃ k : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : ℝ≥0∞) ≤ R n (k n) ω := by
  have hex (n : ℕ) : ∃ k, P (continuousLocal_stoppingWindowError (R n) (τ n) n k) ≤
      ENNReal.ofReal ((1/2 : ℝ)^n) := by
    have hh := (continuousLocal_stoppingWindowError_measure_tendsto P (R n) (τ n)
      (hR n) (hτ n) (hlim n) n).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0<(1/2 : ℝ)^n)))
    obtain ⟨k,hk⟩ := hh.exists
    exact ⟨k,hk.le⟩
  choose k hk using hex
  have hq : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hsum : (∑' n, P (continuousLocal_stoppingWindowError (R n) (τ n) n (k n))) ≠ ⊤ :=
    ne_top_of_le_ne_top hq.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hk)
  refine ⟨k,?_⟩
  filter_upwards [ae_eventually_notMem hsum,hEscape] with ω herr hesc
  intro t
  obtain ⟨m,hm⟩ := exists_nat_ge t
  filter_upwards [herr,hesc ((m+1 : ℕ) : ℝ≥0),eventually_ge_atTop m] with n hn hτn hmn
  apply le_trans (by exact_mod_cast hm : (t : ℝ≥0∞) ≤ ((m : ℝ≥0) : ℝ≥0∞))
  apply le_of_not_gt
  intro hbad
  exact hn ⟨⟨m,by omega⟩,hbad,hτn⟩

end
end ProSto.Martingales
