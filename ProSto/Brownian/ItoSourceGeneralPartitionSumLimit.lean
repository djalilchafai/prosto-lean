import ProSto.Brownian.ItoSourceBoundedPartitionSumLimit
import ProSto.Brownian.ItoSourceCadlagCompactEnvelope

/-! Original unclipped left stochastic sums converge in probability for
every deterministic mesh-to-zero partition sequence on the full adapted
AE-càdlàg domain. No input moment, approximation, stochastic locality or
convergence contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceIto_general_left_partition_sum_inMeasure
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (π : ℕ → SourceItoDeterministicPartition T)
    (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => (π n).stochasticSum (fun t ω => B t ω j) H) atTop
      (sourceItoLocalIntegral hB j H hH hc T) := by
  let amp (k : ℕ) : ℝ≥0 := (k+1 : ℕ)
  let K (k : ℕ) := itoSourceClippedProcess H (amp k)
  let hKA (k : ℕ) := itoSourceClippedProcess_adapted F H hH (amp k)
  let hKC (k : ℕ) := itoSourceClippedProcess_cadlag_ae P H hc (amp k)
  let Ck (k : ℕ) : Set Ω := {ω | sourceItoCompactEnvelope H T ω < ((k+1 : ℕ) : ℝ≥0∞)}
  have hControl (k : ℕ) (ω : Ω) (hcad : IsCadlag (fun t => H t ω)) (hmem : ω ∈ Ck k) :
      ∀ t : ℝ≥0, t ≤ T → |H t ω| ≤ (amp k : ℝ) := by
    apply sourceItoCompactEnvelope_controls_path H T ω hcad (amp k).coe_nonneg
    have he : ENNReal.ofReal (amp k : ℝ)=((k+1 : ℕ) : ℝ≥0∞) := by
      dsimp only [amp]
      simp only [ENNReal.ofReal_coe_nnreal,ENNReal.coe_natCast]
    rw [he]
    exact hmem.le
  have hOutput (k : ℕ) : ∀ᵐ ω ∂P, ω ∈ Ck k → ∀ t : ℝ≥0, t ≤ T →
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) t ω := by
    apply sourceItoLocalIntegral_event_locality hB j H (K k) hH (hKA k) hc (hKC k) (Ck k) T
    filter_upwards [hc] with ω hcad hmem
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have ht := Real.toNNReal_le_iff_le_coe.mpr hr.2
    exact (itoSourceClip_eq_self (amp k) _ (hControl k ω hcad hmem _ ht)).symm
  have hSum (k n : ℕ) (ω : Ω) (hcad : IsCadlag (fun t => H t ω)) (hmem : ω ∈ Ck k) :
      (π n).stochasticSum (fun t ω => B t ω j) H ω=(π n).stochasticSum (fun t ω => B t ω j) (K k) ω := by
    unfold SourceItoDeterministicPartition.stochasticSum itoSourceElementarySum
    apply Finset.sum_congr rfl
    intro i hi
    have ht := (π n).time_le_horizon (Finset.mem_range.mp hi).le
    have he := itoSourceClip_eq_self (amp k) (H ((π n).time i) ω) (hControl k ω hcad hmem _ ht)
    change H ((π n).time i) ω*_ = itoSourceClip (amp k) (H ((π n).time i) ω)*_
    rw [he]
  have hBound (k n : ℕ) (ε : ℝ) :
      P {ω | ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) H ω-sourceItoLocalIntegral hB j H hH hc T ω|} ≤
      P {ω | ((k+1 : ℕ) : ℝ≥0∞) ≤ sourceItoCompactEnvelope H T ω}+
      P {ω | ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) (K k) ω-
        sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) T ω|} := by
    have hsub : {ω | ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) H ω-sourceItoLocalIntegral hB j H hH hc T ω|} ≤ᵐ[P]
        {ω | ((k+1 : ℕ) : ℝ≥0∞) ≤ sourceItoCompactEnvelope H T ω} ∪
        {ω | ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) (K k) ω-
          sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) T ω|} := by
      filter_upwards [hc,hOutput k] with ω hcad hout hbad
      by_cases henv : ((k+1 : ℕ) : ℝ≥0∞) ≤ sourceItoCompactEnvelope H T ω
      · exact Or.inl henv
      · have hmem : ω ∈ Ck k := lt_of_not_ge henv
        apply Or.inr
        have he := congrArg₂ (fun x y : ℝ => |x-y|) (hSum k n ω hcad hmem) (hout hmem T le_rfl)
        change ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) (K k) ω-
          sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) T ω|
        rw [← he]
        exact hbad
    exact (measure_mono_ae hsub).trans (measure_union_le _ _)
  have hTail := sourceItoCompactEnvelope_tail_tendsto_zero P H (fun t => (hH t).mono (F.le t) le_rfl) hc T
  have hClip (k : ℕ) : TendstoInMeasure P (fun n => (π n).stochasticSum (fun t ω => B t ω j) (K k)) atTop
      (sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) T) :=
    sourceIto_bounded_partition_sum_inMeasure hB j (K k) (hKA k) (hKC k) (amp k : ℝ) (amp k).coe_nonneg
      (fun t ω => itoSourceClip_abs_le (amp k) (H t ω)) T π hmesh
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_bot ha).elim
  · intro b hb
    obtain ⟨q,hq0,hqb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hqpos : (0 : ℝ≥0) < q := by exact_mod_cast hq0
    have hquarter : (0 : ℝ≥0∞) < ((q/4 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (div_pos hqpos (by norm_num : (0 : ℝ≥0) < 4))
    obtain ⟨k,hk⟩ := (hTail.eventually (eventually_lt_nhds hquarter)).exists
    have hclip : Tendsto (fun n => P {ω | ε ≤ |(π n).stochasticSum (fun t ω => B t ω j) (K k) ω-
        sourceItoLocalIntegral hB j (K k) (hKA k) (hKC k) T ω|}) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp (hClip k)) ε hε
    have hsum : ((q/4 : ℝ≥0) : ℝ≥0∞)+((q/4 : ℝ≥0) : ℝ≥0∞) < b := by
      calc
        _ = ((q/4+q/4 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add (q/4) (q/4)).symm
        _ < (q : ℝ≥0∞) := by
          apply ENNReal.coe_lt_coe.mpr
          have hp : (0 : ℝ) < q := by exact_mod_cast hqpos
          have hh : (q : ℝ)/4+(q : ℝ)/4 < (q : ℝ) := by linarith
          exact_mod_cast hh
        _ < b := hqb
    filter_upwards [hclip.eventually (eventually_lt_nhds hquarter)] with n hn
    have he := (hBound k n ε).trans (add_le_add hk.le hn.le)
    simpa only [Real.norm_eq_abs] using he.trans_lt hsum

end
end ProSto.Brownian
