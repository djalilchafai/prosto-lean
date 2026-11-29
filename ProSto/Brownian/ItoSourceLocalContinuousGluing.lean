import ProSto.Brownian.ItoSourceCutoffStochasticLocality

/-! A raw pointwise limit preserves the original filtration. Derived
cutoff locality supplies eventual equality on each compact interval on
one full event, hence a genuine continuous untruncated process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

def SourceItoCutoffFamily.localProcess
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => J.process n t ω)

lemma SourceItoCutoffFamily.localProcess_adapted
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) : StronglyAdapted F J.localProcess := fun t =>
  @StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _
    (fun n ω => J.process n t ω) _ _ (fun n => J.adapted n t)

lemma SourceItoCutoffFamily.localProcess_zero
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (ω : Ω) : J.localProcess 0 ω=0 := by
  unfold localProcess
  have he : (fun n => J.process n 0 ω)=(fun _ : ℕ => (0 : ℝ)) := funext (fun n => J.zero n ω)
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq

lemma SourceItoCutoffFamily.localProcess_agrees_integer
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) :
    ∀ᵐ ω ∂P, ∀ r n : ℕ,
      sourceItoLocalEnergy H ((r : ℝ≥0)+1) ω < ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ (r : ℝ≥0)+1 → J.localProcess t ω=J.process n t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ m n r : ℕ,
      sourceItoLocalEnergy H ((r : ℝ≥0)+1) ω < min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ (r : ℝ≥0)+1 → J.process m t ω=J.process n t ω :=
    ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun r => J.locality m n _)))
  filter_upwards [hall] with ω hω r n he t ht
  have hseq : ∀ᶠ m : ℕ in atTop, J.process n t ω=J.process m t ω := by
    apply eventually_atTop.mpr
    refine ⟨n,?_⟩
    intro m hnm
    have hnm' : ((n+1 : ℕ) : ℝ≥0∞) ≤ ((m+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : n+1 ≤ m+1)
    exact (hω m n r (lt_min (he.trans_le hnm') he) t ht).symm
  exact (tendsto_const_nhds.congr' hseq).limUnder_eq

lemma SourceItoCutoffFamily.localProcess_continuous_ae
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) :
    ∀ᵐ ω ∂P, Continuous (fun t => J.localProcess t ω) := by
  have hCC : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => J.process n t ω) := ae_all_iff.mpr J.continuous_ae
  filter_upwards [J.localProcess_agrees_integer,hCC,sourceItoLocalEnergy_source_ae P H hc]
    with ω hloc hcont hfin
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r,hr⟩ := exists_nat_gt (t : ℝ)
  have ht : t < (r : ℝ≥0)+1 := by
    exact_mod_cast hr.trans_le (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfin ((r : ℝ≥0)+1)).2.ne
  have hn' : sourceItoLocalEnergy H ((r : ℝ≥0)+1) ω < ((n+1 : ℕ) : ℝ≥0∞) :=
    hn.trans_le (by exact_mod_cast Nat.le_succ n)
  apply (hcont n).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact hloc r n hn' s hs.le

end
end ProSto.Brownian
