import ProSto.Poisson.InsuranceFortuneCadlag

/-! Labelled valid companion to exam2025:426–428. Actual fortune
 discontinuities are count arrivals carrying nonzero claims. A zero claim
 erases a count jump from the fortune. Ruin detection at arrivals is retained. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceCount_leftLimit_at_arrival (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    Tendsto (sourcePoissonPath w) (𝓝[Iio T] T) (𝓝 n) := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hstep : sourcePoissonArrival w n < (T:ℝ) :=
    sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self n)
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 T, sourcePoissonArrival w n < (u:ℝ) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hstep)
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds hU,self_mem_nhdsWithin] with u hu' hut
  symm
  exact (sourcePoissonCount_eq_iff_bracket w u u.prop hw hu n).mpr ⟨hu'.le,hut⟩

theorem insuranceCount_discontinuous_at_arrival (w : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    ¬ ContinuousAt (sourcePoissonPath w) T := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have ht : (0:ℝ≥0)<T := by
    change (0:ℝ)<sourcePoissonArrival w (n+1)
    simpa [sourcePoissonArrival] using sourcePoissonArrival_strictMono w hw (show 0<n+1 by omega)
  have : NeBot (𝓝[Iio T] T) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hc : sourcePoissonPath w T = n+1 :=
    (sourcePoissonCount_eq_iff_bracket w T T.prop hw hu (n+1)).mpr
      ⟨le_rfl,sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self (n+1))⟩
  intro hh
  have he := tendsto_nhds_unique (insuranceCount_leftLimit_at_arrival w hw hu n)
    (hh.tendsto.mono_left nhdsWithin_le_nhds)
  change n = sourcePoissonPath w T at he
  rw [hc] at he
  omega

theorem insuranceFortune_continuousAt_arrival_iff (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    ContinuousAt (insuranceRuinFortune w X c p) T ↔ X n=0 := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have ht : (0:ℝ≥0)<T := by
    change (0:ℝ)<sourcePoissonArrival w (n+1)
    simpa [sourcePoissonArrival] using sourcePoissonArrival_strictMono w hw (show 0<n+1 by omega)
  have : NeBot (𝓝[Iio T] T) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hl := insuranceFortune_leftLimit_at_arrival w X c p hw hu n
  have hv := insuranceFortune_at_arrival w X c p hw hu n
  change insuranceRuinFortune w X c p T = (c+p*(T:ℝ)-∑ i ∈ Finset.range n,X i)-X n at hv
  constructor
  · intro hh
    have he := tendsto_nhds_unique hl (hh.tendsto.mono_left nhdsWithin_le_nhds)
    change c+p*(T:ℝ)-(∑ i ∈ Finset.range n,X i) = insuranceRuinFortune w X c p T at he
    linarith
  · intro hz
    rw [hz,sub_zero] at hv
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨?_,(insuranceFortune_rightContinuous w X c p hw hu T).mono Ioi_subset_Ici_self⟩
    change Tendsto _ _ (𝓝 (insuranceRuinFortune w X c p T))
    rw [hv]
    exact hl

theorem insuranceFortune_continuousAt_off_arrivals (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (t : ℝ≥0) (hoff : ∀ n, (t:ℝ) ≠ sourcePoissonArrival w (n+1)) :
    ContinuousAt (insuranceRuinFortune w X c p) t := by
  by_cases ht0 : t=0
  · subst t
    have hh := insuranceFortune_rightContinuous w X c p hw hu 0
    have he : Ici (0:ℝ≥0)=univ := by ext u; simp
    rw [he] at hh
    exact hh.continuousAt Filter.univ_mem
  let n := sourcePoissonCount w t
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu n).mp rfl
  have hs : sourcePoissonArrival w n < (t:ℝ) := by
    apply lt_of_le_of_ne hb.1
    intro he
    by_cases hn : n=0
    · apply ht0
      apply Subtype.ext
      simpa [hn,sourcePoissonArrival] using he.symm
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk] at he
      exact hoff k he.symm
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t,
      sourcePoissonArrival w n < (u:ℝ) ∧ (u:ℝ)<sourcePoissonArrival w (n+1) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs hb.2)
  have he : insuranceRuinFortune w X c p =ᶠ[𝓝 t]
      (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n,X i) := by
    filter_upwards [hU] with u hu'
    exact insuranceFortune_affine_cell w X c p hw hu n u ⟨hu'.1.le,hu'.2⟩
  exact (show ContinuousAt (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n,X i) t by fun_prop).congr_of_eventuallyEq he

theorem insuranceFortune_discontinuities_contained_in_nonzero_arrivals
    (w X : ℕ → ℝ) (c p : ℝ) (hw : ∀ i,0<w i)
    (hu : ∀ x : ℝ,∃ n,x<sourcePoissonArrival w n) (t : ℝ≥0)
    (ht : ¬ ContinuousAt (insuranceRuinFortune w X c p) t) :
    ∃ n : ℕ,(t:ℝ)=sourcePoissonArrival w (n+1) ∧ X n≠0 := by
  by_cases he : ∃ n : ℕ,(t:ℝ)=sourcePoissonArrival w (n+1)
  · obtain ⟨n,hn⟩ := he
    refine ⟨n,hn,?_⟩
    intro hz
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    have heq : t=T := Subtype.ext hn
    apply ht
    rw [heq]
    exact (insuranceFortune_continuousAt_arrival_iff w X c p hw hu n).mpr hz
  · exact (ht (insuranceFortune_continuousAt_off_arrivals w X c p hw hu t
      (fun n hn => he ⟨n,hn⟩))).elim

/-- Negative fortune is detected at an actual positive-index count arrival;
zero marks need not be called fortune jumps. -/
theorem insuranceFortune_negative_detected_at_arrival
    (w X : ℕ → ℝ) (c p : ℝ) (hc : 0≤c) (hp : 0≤p)
    (hw : ∀ i,0<w i) (hu : ∀ x : ℝ,∃ n,x<sourcePoissonArrival w n)
    (t : ℝ≥0) (ht : insuranceRuinFortune w X c p t<0) :
    ∃ (n : ℕ) (T : ℝ≥0), (T:ℝ)=sourcePoissonArrival w (n+1) ∧ T≤t ∧
      insuranceRuinFortune w X c p T<0 := by
  let m := sourcePoissonCount w t
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu m).mp rfl
  have hm : m≠0 := by
    intro h0
    have hh : 0 ≤ insuranceRuinFortune w X c p t := by
      simp only [insuranceRuinFortune,show sourcePoissonCount w t=0 from h0,
        Finset.range_zero,Finset.sum_empty,sub_zero]
      exact add_nonneg hc (mul_nonneg hp t.prop)
    linarith
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hcount : sourcePoissonCount w T=n+1 :=
    (sourcePoissonCount_eq_iff_bracket w T T.prop hw hu (n+1)).mpr
      ⟨le_rfl,sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self (n+1))⟩
  refine ⟨n,T,rfl,?_,?_⟩
  · change sourcePoissonArrival w (n+1) ≤ (t:ℝ)
    simpa only [hn] using hb.1
  · have hmul := mul_le_mul_of_nonneg_left (show (T:ℝ)≤(t:ℝ) by
      change sourcePoissonArrival w (n+1) ≤ (t:ℝ)
      simpa only [hn] using hb.1) hp
    change c+p*(t:ℝ)-(∑ i ∈ Finset.range m,X i)<0 at ht
    change c+p*(T:ℝ)-(∑ i ∈ Finset.range (sourcePoissonCount w T),X i)<0
    rw [hcount]
    rw [hn] at ht
    linarith

end ProSto.Poisson
