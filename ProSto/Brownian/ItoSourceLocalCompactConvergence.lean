import ProSto.Brownian.ItoSourceLocalContinuousGluing

/-! The actual untruncated local process agrees with each canonical
cutoff integral before the corresponding energy threshold, and the full
cutoff sequence converges uniformly on compact intervals in probability. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma SourceItoCutoffFamily.localProcess_agrees
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (R : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, sourceItoLocalEnergy H R ω < ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ R → J.localProcess t ω=J.process n t ω := by
  obtain ⟨r,hr⟩ := exists_nat_gt (R : ℝ)
  have hR : R ≤ (r : ℝ≥0)+1 := by
    exact_mod_cast hr.le.trans (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
  have hloc : ∀ᵐ ω ∂P, ∀ m n : ℕ,
      sourceItoLocalEnergy H R ω < min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ R → J.process m t ω=J.process n t ω :=
    ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun n => J.locality m n R))
  filter_upwards [J.localProcess_agrees_integer,hloc,sourceItoLocalEnergy_source_ae P H hc]
    with ω hG hpair hfin n hn t ht
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (hfin ((r : ℝ≥0)+1)).2.ne
  let m := max k n
  have hkm : ((k : ℕ) : ℝ≥0∞) ≤ ((m+1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show k ≤ m+1 from (le_max_left k n).trans (Nat.le_succ m))
  have hm : sourceItoLocalEnergy H ((r : ℝ≥0)+1) ω < ((m+1 : ℕ) : ℝ≥0∞) := hk.trans_le hkm
  have hnm : ((n+1 : ℕ) : ℝ≥0∞) ≤ ((m+1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.add_le_add_right (le_max_right k n) 1
  exact (hG r m hm t (ht.trans hR)).trans (hpair m n (lt_min (hn.trans_le hnm) hn) t ht)

lemma itoSource_pathSupremum_nonpositive_of_zero_before
    (M : ℝ≥0 → Ω → ℝ) (R : ℝ≥0) (ω : Ω)
    (hzero : ∀ t : ℝ≥0, t ≤ R → M t ω=0) :
    pathSupremum (B := fun t ω => |M t ω|) R ω ≤ 0 := by
  apply csSup_le
  · exact ⟨|M 0 ω|,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  · rintro x ⟨t,ht,rfl⟩
    change |M t ω| ≤ 0
    rw [hzero t ht.2,abs_zero]

lemma SourceItoCutoffFamily.localProcess_maximal_error
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (n : ℕ) (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ pathSupremum (B := fun t ω => |J.process n t ω-J.localProcess t ω|) R ω} ≤
      P {ω | ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω} := by
  apply measure_mono_ae
  filter_upwards [J.localProcess_agrees R] with ω hω hbad
  by_contra hn
  have he := hω n (lt_of_not_ge hn)
  have hs := itoSource_pathSupremum_nonpositive_of_zero_before
    (fun t ω => J.process n t ω-J.localProcess t ω) R ω
    (fun t ht => sub_eq_zero.mpr (he t ht).symm)
  exact (not_le.mpr hε) (hbad.trans hs)

lemma SourceItoCutoffFamily.localProcess_ucp
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ε ≤ pathSupremum
      (B := fun t ω => |J.process n t ω-J.localProcess t ω|) R ω}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_bot ha).elim
  · intro b hb
    have htail := sourceItoLocalEnergy_tail_tendsto_zero P F H hH hc R
    filter_upwards [(tendsto_order.mp htail).2 b hb] with n hn
    exact (J.localProcess_maximal_error n R hε).trans_lt hn

end
end ProSto.Brownian
