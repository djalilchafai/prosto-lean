import ProSto.Poisson.InsurancePoissonRuinPathwise
import ProSto.Poisson.SourcePoissonCountRightContinuity

/-! Exam2025:105–122, first insurance question. Exact pathwise geometry for
positive nonexplosive waits and arbitrary signed claims. No sign assumption
on claims is silently added: nondecreasing iff all marks are nonpositive;
continuous iff all marks vanish. The left limit and actual arrival value
retain the strict-ruin source counting convention. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceFortune_affine_cell (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (n : ℕ) (t : ℝ≥0)
    (ht : sourcePoissonArrival w n ≤ t ∧ (t:ℝ) < sourcePoissonArrival w (n+1)) :
    insuranceRuinFortune w X c p t = c+p*(t:ℝ)-∑ i ∈ Finset.range n, X i := by
  rw [insuranceRuinFortune, (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu n).mpr ht]

theorem insuranceFortune_rightContinuous (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ≥0) :
    ContinuousWithinAt (insuranceRuinFortune w X c p) (Ici t) t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu _).mp rfl
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t,
      (u:ℝ) < sourcePoissonArrival w (sourcePoissonCount w t+1) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hb.2)
  have he : (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range (sourcePoissonCount w t), X i)
      =ᶠ[𝓝[Ici t] t] insuranceRuinFortune w X c p := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu' htu
    simp only [insuranceRuinFortune,
      sourcePoissonCount_right_cell w t t.prop hw hu u (by exact_mod_cast htu) hu']
  have hc : Continuous (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range (sourcePoissonCount w t), X i) := by fun_prop
  have hh := hc.continuousWithinAt.tendsto.congr' he
  change Tendsto _ _ (𝓝 (insuranceRuinFortune w X c p t))
  exact hh

theorem insuranceFortune_strictly_increases_within_cell (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (hp : 0 < p)
    (n : ℕ) (s t : ℝ≥0)
    (hs : sourcePoissonArrival w n ≤ s ∧ (s:ℝ) < sourcePoissonArrival w (n+1))
    (ht : sourcePoissonArrival w n ≤ t ∧ (t:ℝ) < sourcePoissonArrival w (n+1))
    (hst : s < t) :
    insuranceRuinFortune w X c p s < insuranceRuinFortune w X c p t := by
  rw [insuranceFortune_affine_cell w X c p hw hu n s hs,
    insuranceFortune_affine_cell w X c p hw hu n t ht]
  have hstR : (s:ℝ) < (t:ℝ) := hst
  nlinarith

/-- The actual pre-jump value, retaining all marks before the selected arrival. -/
theorem insuranceFortune_leftLimit_at_arrival (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
      Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    Tendsto (insuranceRuinFortune w X c p) (𝓝[Iio T] T)
      (𝓝 (c+p*(T:ℝ)-∑ i ∈ Finset.range n, X i)) := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
    Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hstep : sourcePoissonArrival w n < (T:ℝ) :=
    sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self n)
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 T, sourcePoissonArrival w n < (u:ℝ) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hstep)
  have he : (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n, X i)
      =ᶠ[𝓝[Iio T] T] insuranceRuinFortune w X c p := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu' hut
    exact (insuranceFortune_affine_cell w X c p hw hu n u ⟨hu'.le, hut⟩).symm
  have hc : Continuous (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n, X i) := by fun_prop
  exact hc.continuousWithinAt.tendsto.congr' he

theorem insuranceFortune_at_arrival (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
      Finset.sum_nonneg (fun i _ => (hw i).le)⟩
    insuranceRuinFortune w X c p T =
      (c+p*(T:ℝ)-∑ i ∈ Finset.range n, X i)-X n := by
  dsimp only
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
    Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  change insuranceRuinFortune w X c p T = (c+p*(T:ℝ)-∑ i ∈ Finset.range n, X i)-X n
  have hb : sourcePoissonArrival w (n+1) ≤ (T:ℝ) ∧
      (T:ℝ) < sourcePoissonArrival w (n+1+1) :=
    ⟨le_rfl, sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self (n+1))⟩
  rw [insuranceFortune_affine_cell w X c p hw hu (n+1) T hb, Finset.sum_range_succ]
  ring

theorem insuranceFortune_monotone_implies_nonpositive_marks (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (hmono : Monotone (insuranceRuinFortune w X c p)) : ∀ n, X n ≤ 0 := by
  intro n
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
    Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hpos : (0:ℝ≥0) < T := by
    have hh := sourcePoissonArrival_strictMono w hw (show 0 < n+1 by omega)
    convert! hh using 1
  have : NeBot (𝓝[Iio T] T) := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  have hh := le_of_tendsto (insuranceFortune_leftLimit_at_arrival w X c p hw hu n)
    (show ∀ᶠ u in 𝓝[Iio T] T, insuranceRuinFortune w X c p u ≤ insuranceRuinFortune w X c p T from by
      filter_upwards [self_mem_nhdsWithin] with u hut
      exact hmono hut.le)
  have hval := insuranceFortune_at_arrival w X c p hw hu n
  change insuranceRuinFortune w X c p T = _ at hval
  change c+p*(T:ℝ)-(∑ i ∈ Finset.range n, X i) ≤ insuranceRuinFortune w X c p T at hh
  linarith

theorem insuranceFortune_monotone_of_nonpositive_marks (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (hp : 0 ≤ p) (hX : ∀ n, X n ≤ 0) : Monotone (insuranceRuinFortune w X c p) := by
  intro s t hst
  have hs := (sourcePoissonCount_eq_iff_bracket w s s.prop hw hu _).mp rfl
  have ht := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu _).mp rfl
  have hn : sourcePoissonCount w s ≤ sourcePoissonCount w t := by
    by_contra hh
    have he : sourcePoissonCount w t+1 ≤ sourcePoissonCount w s := by omega
    have he' := (sourcePoissonArrival_strictMono w hw).monotone he
    have hstR : (s:ℝ) ≤ (t:ℝ) := hst
    linarith
  have hsum : (∑ i ∈ Finset.range (sourcePoissonCount w t), X i) ≤
      ∑ i ∈ Finset.range (sourcePoissonCount w s), X i :=
    Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono hn) (fun i _ _ => hX i)
  have hstR : (s:ℝ) ≤ (t:ℝ) := hst
  dsimp only [insuranceRuinFortune]
  nlinarith

theorem insuranceFortune_monotone_iff (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (hp : 0 ≤ p) :
    Monotone (insuranceRuinFortune w X c p) ↔ ∀ n, X n ≤ 0 :=
  ⟨insuranceFortune_monotone_implies_nonpositive_marks w X c p hw hu,
    insuranceFortune_monotone_of_nonpositive_marks w X c p hw hu hp⟩

theorem insuranceFortune_continuous_implies_zero_marks (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (hc : Continuous (insuranceRuinFortune w X c p)) : ∀ n, X n = 0 := by
  intro n
  let T : ℝ≥0 := ⟨sourcePoissonArrival w (n+1),
    Finset.sum_nonneg (fun i _ => (hw i).le)⟩
  have hpos : (0:ℝ≥0) < T := by
    have hh := sourcePoissonArrival_strictMono w hw (show 0 < n+1 by omega)
    convert! hh using 1
  have : NeBot (𝓝[Iio T] T) := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  have hh := tendsto_nhds_unique (insuranceFortune_leftLimit_at_arrival w X c p hw hu n)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hval := insuranceFortune_at_arrival w X c p hw hu n
  change insuranceRuinFortune w X c p T = _ at hval
  change c+p*(T:ℝ)-(∑ i ∈ Finset.range n, X i) = insuranceRuinFortune w X c p T at hh
  linarith

theorem insuranceFortune_continuous_iff (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    Continuous (insuranceRuinFortune w X c p) ↔ ∀ n, X n = 0 := by
  refine ⟨insuranceFortune_continuous_implies_zero_marks w X c p hw hu, ?_⟩
  intro hX
  have he : insuranceRuinFortune w X c p = (fun t : ℝ≥0 => c+p*(t:ℝ)) := by
    funext t
    simp [insuranceRuinFortune, hX]
  rw [he]
  fun_prop

theorem insuranceFortune_not_antitone (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (hp : 0 < p) :
    ¬ Antitone (insuranceRuinFortune w X c p) := by
  let t : ℝ≥0 := ⟨w 0 / 2, (div_pos (hw 0) (by norm_num)).le⟩
  have htpos : (0:ℝ≥0) < t := by change (0:ℝ) < w 0/2; exact div_pos (hw 0) (by norm_num)
  have hs : sourcePoissonArrival w 0 ≤ (0:ℝ≥0) ∧
      ((0:ℝ≥0):ℝ) < sourcePoissonArrival w (0+1) := by
    simp [sourcePoissonArrival, hw 0]
  have ht : sourcePoissonArrival w 0 ≤ (t:ℝ) ∧
      (t:ℝ) < sourcePoissonArrival w (0+1) := by
    simp only [sourcePoissonArrival, Finset.range_zero, Finset.sum_empty,
      zero_add, Finset.sum_range_one]
    change 0 ≤ w 0/2 ∧ w 0/2 < w 0
    constructor <;> linarith [hw 0]
  have hg := insuranceFortune_strictly_increases_within_cell w X c p hw hu hp 0 0 t hs ht htpos
  intro ha
  exact (not_le_of_gt hg) (ha htpos.le)

end ProSto.Poisson
