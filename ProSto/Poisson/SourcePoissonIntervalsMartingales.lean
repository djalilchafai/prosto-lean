import ProSto.Poisson.SourcePoissonNaturalFiltration
import ProSto.Poisson.SourcePpsLongTimeEstimation
import ProSto.Poisson.PpsCharacterizationCountingToIncrements
import ProSto.Martingales.SourceIndependentSumMartingale
import Mathlib.Probability.Martingale.Centering

/-!
# Tops in intervals and martingales (ch-poisson.tex 938–963)

* Line 939: `N_{t+s}-N_s` is the number of tops (arrival times `T_k`, `k ≥ 1`)
  in `(s, t+s]`.
* Lines 940–943 (refinement `disjoint-interval-count-independence`): for
  disjoint bounded intervals `I, J ⊆ ℝ₊` of positive length (any of the four
  endpoint conventions), the numbers of tops `N_I`, `N_J` are independent with
  laws `Poi(λ|I|)`, `Poi(λ|J|)`.
* Lines 952–963 (refinements `Bernoulli-compensator`, `Poisson-compensator`):
  the Bernoulli process is a submartingale for its canonical filtration, with
  Doob decomposition `B_n = (B_n - np) + np` (the predictable part of Doob's
  decomposition is `np`); the Poisson process is a continuous-time
  submartingale for its natural filtration, `N_t - λt` is a martingale, and
  `N_t = (N_t - λt) + λt` with deterministic continuous nondecreasing
  compensator `λt`.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-! ## Tops in an interval -/

/-- The set of tops (indices `k ≥ 1` of arrival times `T_k`) in a set `A`. -/
def sourcePoissonTops (w : ℕ → ℝ) (A : Set ℝ) : Set ℕ :=
  {k | 1 ≤ k ∧ sourcePoissonArrival w k ∈ A}

/-- The number of tops in `A`. -/
def sourcePoissonTopCount (w : ℕ → ℝ) (A : Set ℝ) : ℕ := (sourcePoissonTops w A).ncard

theorem sourcePoissonArrival_le_iff_le_count (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    sourcePoissonArrival w k ≤ t ↔ k ≤ sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  have hm := sourcePoissonArrival_strictMono w hp
  constructor
  · intro hk
    by_contra h
    push Not at h
    have : sourcePoissonArrival w (sourcePoissonCount w t + 1) ≤ sourcePoissonArrival w k :=
      hm.monotone (by omega)
    linarith [hb.2]
  · intro hk
    exact (hm.monotone hk).trans hb.1

/-- Line 939: for a positive nonexplosive clock and `s, t ≥ 0`, the tops in
`(s, t+s]` are exactly the indices `N_s < k ≤ N_{t+s}`, so their number is
`N_{t+s} - N_s`. -/
theorem sourcePoissonTops_Ioc (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sourcePoissonTops w (Ioc s (t+s)) =
      ↑(Finset.Ioc (sourcePoissonCount w s) (sourcePoissonCount w (t+s))) ∧
    sourcePoissonTopCount w (Ioc s (t+s)) = sourcePoissonCount w (t+s) - sourcePoissonCount w s := by
  have hset : sourcePoissonTops w (Ioc s (t+s)) =
      ↑(Finset.Ioc (sourcePoissonCount w s) (sourcePoissonCount w (t+s))) := by
    ext k
    simp only [sourcePoissonTops, mem_ofPred_eq, mem_Ioc, Finset.coe_Ioc]
    rw [← not_le, sourcePoissonArrival_le_iff_le_count w hp hu s hs,
      sourcePoissonArrival_le_iff_le_count w hp hu (t+s) (by linarith)]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  refine ⟨hset, ?_⟩
  rw [sourcePoissonTopCount, hset, Set.ncard_coe_finset, Nat.card_Ioc]

/-- Line 939 for the actual iid clock: almost surely, for all `s, t ≥ 0`,
`N_{t+s} - N_s` is the number of tops in `(s, t+s]`. -/
theorem source_pps_increment_counts_tops {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      sourcePoissonTopCount (fun i => E i ω) (Ioc s (t+s)) =
        sourcePoissonCount (fun i => E i ω) (t+s) - sourcePoissonCount (fun i => E i ω) s := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  intro s t hs ht
  exact (sourcePoissonTops_Ioc _ hw.1 hw.2 s t hs ht).2

theorem gammaMeasure_singleton (a r c : ℝ) : gammaMeasure a r {c} = 0 := by
  rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton c)]
  have : (volume : Measure ℝ).restrict {c} = 0 :=
    Measure.restrict_eq_zero.mpr Real.volume_singleton
  rw [this, lintegral_zero_measure]

/-- Almost surely no top falls at a prescribed time `c`. -/
theorem sourcePoisson_no_top_at {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → sourcePoissonArrival (fun i => E i ω) k ≠ c := by
  rw [ae_all_iff]
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ae_of_all _ (fun _ h => absurd h (by norm_num))
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hg := sourcePoisson_arrival_gamma_law P E rate hr hlaw hind j
  have hT : Measurable (fun ω => sourcePoissonArrival (fun i => E i ω) (j+1)) :=
    (measurable_sourcePoissonArrival (j+1)).comp (measurable_pi_iff.mpr hE)
  have h0 : P {ω | sourcePoissonArrival (fun i => E i ω) (j+1) = c} = 0 := by
    have := hg.measure_eq (p := fun x => x = c) (measurableSet_singleton c)
    rw [show {x : ℝ | x = c} = {c} from rfl, gammaMeasure_singleton] at this
    exact this
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_ofPred_eq, not_forall] at hω
  obtain ⟨_, h⟩ := hω
  exact not_not.mp h

/-- Lines 940–943 (`disjoint-interval-count-independence`): let `I`, `J` be
disjoint bounded intervals of `ℝ₊` with endpoints `0 ≤ a < b`, `0 ≤ c < d`
(`Ioo a b ⊆ I ⊆ Icc a b`, idem for `J`: any endpoint convention), of lengths
`|I| = b - a > 0`, `|J| = d - c > 0`. Then the numbers of tops `N_I`, `N_J` are
independent, of laws `Poi(λ|I|)` and `Poi(λ|J|)`. -/
theorem source_pps_disjoint_interval_counts {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (I J : Set ℝ) (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d)
    (hI₁ : Ioo a b ⊆ I) (hI₂ : I ⊆ Icc a b) (hJ₁ : Ioo c d ⊆ J) (hJ₂ : J ⊆ Icc c d)
    (hIJ : Disjoint I J) :
    volume I = ENNReal.ofReal (b - a) ∧ volume J = ENNReal.ofReal (d - c) ∧
    IndepFun (fun ω => sourcePoissonTopCount (fun i => E i ω) I)
      (fun ω => sourcePoissonTopCount (fun i => E i ω) J) P ∧
    HasLaw (fun ω => sourcePoissonTopCount (fun i => E i ω) I)
      (poissonMeasure (Real.toNNReal (rate * (b - a)))) P ∧
    HasLaw (fun ω => sourcePoissonTopCount (fun i => E i ω) J)
      (poissonMeasure (Real.toNNReal (rate * (d - c)))) P := by
  set N : Ω → ℝ → ℕ := fun ω t => sourcePoissonCount (fun i => E i ω) t
  have hII : PpsSourcePoissonIncrements P N rate :=
    pps_source_counting_implies_poisson_increments P N rate hr
      ⟨E, hE, hlaw, hind, ae_of_all _ (fun _ _ _ => rfl)⟩
  -- top count in an interval is the increment, almost surely
  have hcount : ∀ (K : Set ℝ) (x y : ℝ), 0 ≤ x → x < y → Ioo x y ⊆ K → K ⊆ Icc x y →
      (fun ω => sourcePoissonTopCount (fun i => E i ω) K) =ᵐ[P] fun ω => N ω y - N ω x := by
    intro K x y hx hxy hK₁ hK₂
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind,
      sourcePoisson_no_top_at P E hE rate hr hlaw hind x,
      sourcePoisson_no_top_at P E hE rate hr hlaw hind y] with ω hw hx' hy'
    have hset : sourcePoissonTops (fun i => E i ω) K =
        sourcePoissonTops (fun i => E i ω) (Ioc x ((y - x) + x)) := by
      ext k
      simp only [sourcePoissonTops, mem_ofPred_eq, sub_add_cancel, mem_Ioc]
      constructor
      · rintro ⟨hk, hK⟩
        have h := hK₂ hK
        exact ⟨hk, lt_of_le_of_ne h.1 (Ne.symm (hx' k hk)), h.2⟩
      · rintro ⟨hk, h1, h2⟩
        exact ⟨hk, hK₁ ⟨h1, lt_of_le_of_ne h2 (hy' k hk)⟩⟩
    have := (sourcePoissonTops_Ioc _ hw.1 hw.2 x (y - x) hx (by linarith)).2
    simp only [sub_add_cancel] at this
    simp only [sourcePoissonTopCount, hset, sub_add_cancel] at this ⊢
    exact this
  have hvol : ∀ (K : Set ℝ) (x y : ℝ), x < y → Ioo x y ⊆ K → K ⊆ Icc x y →
      volume K = ENNReal.ofReal (y - x) := by
    intro K x y hxy hK₁ hK₂
    apply le_antisymm
    · exact (measure_mono hK₂).trans (by rw [Real.volume_Icc])
    · exact (by rw [Real.volume_Ioo] : ENNReal.ofReal (y - x) = volume (Ioo x y)).le.trans
        (measure_mono hK₁)
  -- disjointness forces the intervals to be ordered
  have horder : b ≤ c ∨ d ≤ a := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    set z := (max a c + min b d) / 2
    have hz1 : max a c < z := by
      have : max a c < min b d := max_lt (lt_min hab (by linarith)) (lt_min h1 hcd)
      simp only [z]; linarith
    have hz2 : z < min b d := by
      have : max a c < min b d := max_lt (lt_min hab (by linarith)) (lt_min h1 hcd)
      simp only [z]; linarith
    have hzI : z ∈ I := hI₁ ⟨(le_max_left _ _).trans_lt hz1, hz2.trans_le (min_le_left _ _)⟩
    have hzJ : z ∈ J := hJ₁ ⟨(le_max_right _ _).trans_lt hz1, hz2.trans_le (min_le_right _ _)⟩
    exact hIJ.ne_of_mem hzI hzJ rfl
  -- independence of two increments on an ordered grid
  have hgrid : ∀ x y u v : ℝ, 0 ≤ x → x ≤ y → y ≤ u → u ≤ v →
      IndepFun (fun ω => N ω y - N ω x) (fun ω => N ω v - N ω u) P := by
    intro x y u v hx hxy hyu huv
    let time : Fin 4 → ℝ := ![x, y, u, v]
    have hfam := hII.1 3 time
      (fun i => by fin_cases i <;> simp [time] <;> linarith)
      (fun i => by fin_cases i <;> simp [time] <;> linarith)
    have := hfam.indepFun (i := 0) (j := 2) (by decide)
    simpa [time] using this
  refine ⟨hvol I a b hab hI₁ hI₂, hvol J c d hcd hJ₁ hJ₂, ?_, ?_, ?_⟩
  · have hind2 : IndepFun (fun ω => N ω b - N ω a) (fun ω => N ω d - N ω c) P := by
      rcases horder with h | h
      · exact hgrid a b c d ha hab.le h hcd.le
      · exact (hgrid c d a b hc hcd.le h hab.le).symm
    exact hind2.congr (hcount I a b ha hab hI₁ hI₂).symm (hcount J c d hc hcd hJ₁ hJ₂).symm
  · exact (hII.2 a b ha hab.le).congr (hcount I a b ha hab hI₁ hI₂)
  · exact (hII.2 c d hc hcd.le).congr (hcount J c d hc hcd hJ₁ hJ₂)

/-! ## Martingales, lines 952–963 -/

/-- Lines 953–956 (`Bernoulli-compensator`): the Bernoulli process
`B_n = Y_1+⋯+Y_n` (`Y` iid `Bin(1,p)`) is a submartingale for its canonical
filtration; `B_n - np` is a martingale; the predictable part of Doob's
decomposition is a.s. `np` and its martingale part is a.s. `B_n - np`, so
`B_n = (B_n - np) + np`. -/
theorem source_bernoulli_doob_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (p : unitInterval) (hlaw : ∀ i, HasLaw (Y i) (Ber((1 : ℝ), 0, p)) P) (hind : iIndepFun Y P) :
    let B := ProSto.Martingales.simpleWalkPath Y
    let F := Filtration.natural B
      (fun n => (ProSto.Martingales.simpleWalkPath_measurable Y hY n).stronglyMeasurable)
    Submartingale B F P ∧ Martingale (fun n ω => B n ω - n * p) F P ∧
    (∀ n, predictablePart B F P n =ᵐ[P] fun _ => (n : ℝ) * p) ∧
    (∀ n, martingalePart B F P n =ᵐ[P] fun ω => B n ω - n * p) ∧
    (∀ n ω, B n ω = (B n ω - n * p) + n * p) := by
  intro B F
  have hI : ∀ n, Integrable (Y n) P := fun n =>
    (hlaw n).integrable (sourceBernoulli_mean_variance p).1
  have hd : ∀ n, ∫ ω, Y n ω ∂P = p := fun n =>
    ((hlaw n).integral_eq).trans (sourceBernoulli_mean_variance p).2.2.1
  have h := ProSto.Martingales.source_independent_sum_martingale P Y hY hind hI 0 p hd
  simp only [add_zero] at h
  obtain ⟨-, -, -, -, -, hlast, hmart, -, hsub⟩ := h
  have hsub' : Submartingale B F P := hsub (by exact_mod_cast p.2.1)
  have hpred : ∀ n, predictablePart B F P n =ᵐ[P] fun _ => (n : ℝ) * p := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ i, (P[Y i | F i]) ω = p := ae_all_iff.mpr hlast
    have hinc : ∀ i, B (i+1) - B i = Y i := by
      intro i; funext ω
      simp [B, ProSto.Martingales.simpleWalkPath, Finset.sum_range_succ]
    filter_upwards [hall] with ω hω
    simp only [predictablePart, hinc, Finset.sum_apply, hω, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  refine ⟨hsub', hmart, hpred, fun n => ?_, fun n ω => by ring⟩
  filter_upwards [hpred n] with ω hω
  simp [martingalePart, hω]

/-- The compensated Poisson process `N_t - λt`. -/
def sourcePoissonCompensated {Ω : Type*} (E : ℕ → Ω → ℝ) (rate : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (sourcePoissonCount (fun i => E i ω) t : ℝ) - rate * t

/-- Lines 956–963 (`Poisson-compensator`): for the simple Poisson process of
intensity `λ` built from iid `Exp(λ)` spacings, with its exact natural
(continuous-time) filtration `F_t = σ(N_u, u ≤ t)`: `N_t - λt` is a
martingale, `N` is a submartingale, and `N_t = (N_t - λt) + λt` with the
deterministic, continuous, nondecreasing compensator `A_t = λt`, `A_0 = 0`. -/
theorem source_poisson_doob_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Martingale (sourcePoissonCompensated E rate) (sourcePoissonNaturalFiltration E hE) P ∧
    Submartingale (fun (t : ℝ≥0) ω => (sourcePoissonCount (fun i => E i ω) t : ℝ))
      (sourcePoissonNaturalFiltration E hE) P ∧
    (∀ (t : ℝ≥0) ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) =
      sourcePoissonCompensated E rate t ω + rate * t) ∧
    Monotone (fun t : ℝ≥0 => rate * (t : ℝ)) ∧ Continuous (fun t : ℝ≥0 => rate * (t : ℝ)) ∧
    rate * ((0 : ℝ≥0) : ℝ) = 0 := by
  set F := sourcePoissonNaturalFiltration E hE
  set Nr : ℝ≥0 → Ω → ℝ := fun t ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)
  have hint : ∀ t : ℝ≥0, Integrable (Nr t) P ∧ ∫ ω, Nr t ω ∂P = rate * t := by
    intro t
    have hc := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t t.prop
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw ⟨rate*t, mul_nonneg hr.le t.prop⟩)
        (poissonMeasure ⟨rate*t, mul_nonneg hr.le t.prop⟩) := ⟨by fun_prop, rfl⟩
    have hR := hcast.comp hc
    exact ⟨hR.integrable (integrable_id_realPoissonUnitLaw _),
      (hR.integral_eq).trans (integral_id_realPoissonUnitLaw _)⟩
  have hadN : StronglyAdapted F Nr := by
    intro t
    have hm : Measurable[MeasurableSpace.comap (fun ω => sourcePoissonIidPath E ω t) inferInstance]
        (Nr t) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (comap_measurable _)
    exact (hm.mono (le_iSup_of_le (⟨t, le_rfl⟩ : {u : ℝ≥0 // u ≤ t}) le_rfl) le_rfl).stronglyMeasurable
  have hadM : StronglyAdapted F (sourcePoissonCompensated E rate) :=
    fun t => (hadN t).sub stronglyMeasurable_const
  have hcond : ∀ s t : ℝ≥0, s ≤ t →
      P[Nr t | F s] =ᵐ[P] fun ω => Nr s ω + rate * ((t : ℝ) - s) := by
    intro s t hst
    set B : Ω → ℝ := fun ω => (sourcePoissonIidShift E s ω (t - s) : ℝ)
    have hshift : Measurable (sourcePoissonIidShift E s) :=
      (measurable_sourcePoissonShiftedPath s).comp (Measurable.of_eval hE)
    have hBm : StronglyMeasurable[MeasurableSpace.comap (sourcePoissonIidShift E s) inferInstance] B :=
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        ((measurable_pi_apply (t - s)).comp (comap_measurable _))).stronglyMeasurable
    have hBeq : B =ᵐ[P] fun ω => Nr t ω - Nr s ω := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
      simp only [B, Nr, sourcePoissonIidShift, sourcePoissonShiftedPath]
      have hts : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = t := by
        rw [← NNReal.coe_add, add_tsub_cancel_of_le hst]
      rw [hts, Nat.cast_sub (sourcePoissonCount_mono _ s t s.prop (by exact_mod_cast hst) hw.1 hw.2)]
    have hBi : Integrable B P := ((hint t).1.sub (hint s).1).congr hBeq.symm
    have hBint : ∫ ω, B ω ∂P = rate * ((t : ℝ) - s) := by
      rw [integral_congr_ae hBeq, integral_sub (hint t).1 (hint s).1, (hint t).2, (hint s).2]
      ring
    have hindep := sourcePoisson_iid_shifted_independent_naturalPast P E hE rate hr hlaw hind s
    have hcB : P[B | F s] =ᵐ[P] fun _ => rate * ((t : ℝ) - s) := by
      have := condExp_indep_eq hshift.comap_le (F.le s) hBm hindep
      rw [hBint] at this
      exact this
    have hdec : Nr t =ᵐ[P] fun ω => Nr s ω + B ω := by
      filter_upwards [hBeq] with ω hω
      rw [hω]; ring
    have hcA : P[Nr s | F s] = Nr s :=
      condExp_of_stronglyMeasurable (F.le s) (hadN s) (hint s).1
    have hadd := condExp_add (hint s).1 hBi (F s)
    filter_upwards [condExp_congr_ae hdec, hadd, hcB] with ω h1 h2 h3
    rw [h1]
    change (P[Nr s + B | F s]) ω = _
    rw [h2, Pi.add_apply, hcA, h3]
  have hmart : Martingale (sourcePoissonCompensated E rate) F P := by
    refine ⟨hadM, fun s t hst => ?_⟩
    have hsub := condExp_sub (hint t).1 (integrable_const (rate * (t : ℝ)) (μ := P)) (F s)
    rw [condExp_const (F.le s)] at hsub
    have heq : sourcePoissonCompensated E rate t = Nr t - fun _ => rate * (t : ℝ) := rfl
    rw [heq]
    filter_upwards [hsub, hcond s t hst] with ω h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp only [sourcePoissonCompensated, Nr]
    ring
  refine ⟨hmart, ⟨hadN, fun s t hst => ?_, fun t => (hint t).1⟩,
    fun t ω => by simp [sourcePoissonCompensated], ?_, by fun_prop, by simp⟩
  · filter_upwards [hcond s t hst] with ω h
    rw [h]
    have : 0 ≤ rate * ((t : ℝ) - s) := mul_nonneg hr.le (sub_nonneg.mpr (by exact_mod_cast hst))
    linarith
  · intro s t hst
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hr.le

end ProSto.Poisson
