import ProSto.Martingales.DoobMaximalSourceTheorem
import ProSto.Martingales.DoobMaxFirstHitMeasurable
import ProSto.Martingales.DoobMaxFirstHitIndicator
import ProSto.Martingales.DoobMaxFirstHitConditionalPullout
import ProSto.Martingales.DoobMaxFirstHitIntegratedBound
import ProSto.Martingales.DoobMaxSubmartingaleConditional
import ProSto.Martingales.DoobMaximalInequalityFirstHitSum
import ProSto.Martingales.DoobQueueMomentTonelli
import ProSto.Martingales.DoobPowerMomentMonotonicity
import ProSto.Martingales.DoobFiniteMaximumPremises
import ProSto.Martingales.DoobWeightedMeasureBridge
import ProSto.Martingales.DoobMaximalFiniteLpFull

/-!
# The proof of Doob's maximal inequality, step by step

Source: `ch-martingales.tex`, proof of `doobmaxineq`, lines 1535–1596,
including the footnote on the moment/tail relation (lines 1561–1563).
`X*_n = max_{0≤k≤n} X_k` is the recursive running maximum
`doobFiniteMaximum X n`, whose value is the literal finite maximum
(`source_doob_proof_maximum_eq_sup'`). The first hitting time
`T = inf{n : X_n ≥ r}` takes values in `ℕ∞` (`⊤` when the level is never
reached). All expectations of nonnegative quantities in item (ii) are
extended-valued lower integrals, as in the source's “dans `[0,+∞]`”.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The literal running maximum `max_{0≤k≤n} X_k`. -/
theorem source_doob_proof_maximum_eq_sup' {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    doobFiniteMaximum X n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => X k ω) := by
  induction n with
  | zero => simp [doobFiniteMaximum]
  | succ n ih =>
    apply le_antisymm
    · change max (doobFiniteMaximum X n ω) (X (n + 1) ω) ≤ _
      refine max_le ?_ (Finset.le_sup' (fun k => X k ω) (by simp))
      rw [ih]
      exact Finset.sup'_le _ _ fun k hk => Finset.le_sup' (fun k => X k ω)
        (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    · refine Finset.sup'_le _ _ fun k hk => ?_
      change X k ω ≤ max (doobFiniteMaximum X n ω) (X (n + 1) ω)
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with h | h
      · exact le_max_of_le_left (doobSource_coordinate_le_maximum X ω k n (by omega))
      · subst h; exact le_max_right _ _

/-- The source's hitting time `T = inf{n ∈ ℕ : X_n ≥ r}`, with `inf ∅ = ∞`. -/
noncomputable def sourceDoobHitTime {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) : ℕ∞ := by
  classical
  exact if h : ∃ n, r ≤ X n ω then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem sourceDoobHitTime_eq_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) (k : ℕ) :
    sourceDoobHitTime X r ω = k ↔ (∀ j < k, X j ω < r) ∧ r ≤ X k ω := by
  classical
  unfold sourceDoobHitTime
  by_cases h : ∃ n, r ≤ X n ω
  · rw [dite_eq_left h, Nat.cast_inj, Nat.find_eq_iff]
    simp only [not_le]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  · rw [dite_eq_right h]
    simp only [ENat.top_ne_natCast, false_iff, not_and]
    exact fun _ hk => h ⟨k, hk⟩

theorem sourceDoobHitTime_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) (n : ℕ) :
    sourceDoobHitTime X r ω ≤ n ↔ ∃ k ≤ n, r ≤ X k ω := by
  classical
  unfold sourceDoobHitTime
  by_cases h : ∃ n, r ≤ X n ω
  · rw [dite_eq_left h, Nat.cast_le, Nat.find_le_iff]
  · rw [dite_eq_right h]
    constructor
    · intro h'; exact absurd (top_le_iff.mp h') (ENat.natCast_ne_top n)
    · rintro ⟨k, -, hk⟩; exact absurd ⟨k, hk⟩ h

private theorem hit_eq_first_hit {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (k : ℕ) :
    {ω | sourceDoobHitTime X r ω = k} = doobFirstHitAt X r k := by
  ext ω
  simp only [mem_ofPred_eq, sourceDoobHitTime_eq_iff, doobFirstHitAt, Finset.mem_range]
  exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

private theorem hit_le_eq_crossed {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) :
    {ω | sourceDoobHitTime X r ω ≤ n} = doobCrossedBy X r n := by
  ext ω
  simp only [mem_ofPred_eq, sourceDoobHitTime_le_iff, doobCrossedBy, Finset.mem_range,
    Nat.lt_succ_iff]

/-- Source lines 1537–1540: `{T=k} = {X_0<r,…,X_{k-1}<r, X_k≥r} ∈ 𝓕_k`. -/
theorem source_doob_hit_time_event
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Adapted ℱ X) (r : ℝ) (k : ℕ) :
    {ω | sourceDoobHitTime X r ω = k} = {ω | (∀ j < k, X j ω < r) ∧ r ≤ X k ω} ∧
      MeasurableSet[ℱ k] {ω | sourceDoobHitTime X r ω = k} := by
  refine ⟨by ext ω; exact sourceDoobHitTime_eq_iff X r ω k, ?_⟩
  rw [hit_eq_first_hit]
  exact doob_first_hit_event_measurable ℱ X hX r k

/-- Source lines 1541–1546: the pointwise/conditional chain
`r 1_{T=k} ≤ X_k 1_{T=k} ≤ E(X_n|𝓕_k) 1_{T=k} = E(X_n 1_{T=k}|𝓕_k)`. -/
theorem source_doob_hit_time_chain
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (r : ℝ) (k n : ℕ) (hkn : k ≤ n) :
    let I : Ω → ℝ := Set.indicator {ω | sourceDoobHitTime X r ω = k} (fun _ => (1 : ℝ))
    (∀ ω, r * I ω ≤ X k ω * I ω) ∧
      (fun ω => X k ω * I ω) ≤ᵐ[μ] (fun ω => μ[X n | ℱ k] ω * I ω) ∧
      (fun ω => μ[X n | ℱ k] ω * I ω) =ᵐ[μ] μ[(fun ω => X n ω * I ω) | ℱ k] := by
  intro I
  have hI : I = Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) := by
    simp only [I, hit_eq_first_hit]
  rw [hI]
  exact ⟨threshold_mul_first_hit_indicator_le X r k,
    submartingale_first_hit_conditional_product μ ℱ X hX r k n hkn,
    condExp_mul_first_hit_indicator μ ℱ X hX.1.adapted r k n (hX.integrable n)⟩

private theorem mul_indicator_one {Ω : Type*} (f : Ω → ℝ) (A : Set Ω) :
    (fun ω => f ω * A.indicator (fun _ => (1 : ℝ)) ω) = A.indicator f := by
  funext ω; by_cases h : ω ∈ A <;> simp [h]

/-- Source lines 1547–1548: taking expectations, `r P(T=k) ≤ E(X_n 1_{T=k})`
for `k ≤ n`; then summing over `0 ≤ k ≤ n`, the events `{T=k}` partition
`{T ≤ n}`, so probabilities and the expectations add up. -/
theorem source_doob_hit_time_expectation_and_sum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∀ k ≤ n, r * μ.real {ω | sourceDoobHitTime X r ω = k} ≤
      ∫ ω, X n ω * Set.indicator {ω | sourceDoobHitTime X r ω = k} (fun _ => (1 : ℝ)) ω ∂μ) ∧
    μ.real {ω | sourceDoobHitTime X r ω ≤ n} =
      ∑ k ∈ Finset.range (n + 1), μ.real {ω | sourceDoobHitTime X r ω = k} ∧
    (∫ ω, X n ω * Set.indicator {ω | sourceDoobHitTime X r ω ≤ n} (fun _ => (1 : ℝ)) ω ∂μ) =
      ∑ k ∈ Finset.range (n + 1),
        ∫ ω, X n ω * Set.indicator {ω | sourceDoobHitTime X r ω = k} (fun _ => (1 : ℝ)) ω ∂μ := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | sourceDoobHitTime X r ω = k} := fun k =>
    ℱ.le k _ (source_doob_hit_time_event ℱ X hX.1.adapted r k).2
  have hunion : {ω | sourceDoobHitTime X r ω ≤ n} =
      ⋃ k ∈ Finset.range (n + 1), {ω | sourceDoobHitTime X r ω = k} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
      exact ⟨m, by rw [← hm] at h; exact Nat.lt_succ_of_le (Nat.cast_le.mp h), hm.symm⟩
    · rintro ⟨k, hk, h⟩; rw [h]; exact Nat.cast_le.mpr (Nat.le_of_lt_succ hk)
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun k : ℕ => {ω | sourceDoobHitTime X r ω = k}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (by
      have : (i : ℕ∞) = j := hi.symm.trans hj
      exact_mod_cast this)
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [hit_eq_first_hit]
    exact doob_first_hit_integrated_bound μ ℱ X hX.1.adapted hNonneg hX r hr k n hk
      (hX.integrable n)
  · rw [hunion]; exact measureReal_biUnion_finset hdisj (fun k _ => hmeas k)
  · simp only [mul_indicator_one]
    rw [integral_indicator (by rw [hunion]; exact Finset.measurableSet_biUnion _ fun k _ => hmeas k)]
    simp only [fun k => integral_indicator (μ := μ) (f := X n) (hmeas k)]
    rw [hunion]
    exact integral_biUnion_finset _ (fun k _ => hmeas k) hdisj
      (fun k _ => (hX.integrable n).integrableOn)

/-- Source lines 1549–1551, obtained by summing the previous inequalities:
`r P(T ≤ n) ≤ E(X_n 1_{T ≤ n})`. -/
theorem source_doob_hit_time_summed
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    r * μ.real {ω | sourceDoobHitTime X r ω ≤ n} ≤
      ∫ ω, X n ω * Set.indicator {ω | sourceDoobHitTime X r ω ≤ n} (fun _ => (1 : ℝ)) ω ∂μ := by
  obtain ⟨hk, hP, hE⟩ := source_doob_hit_time_expectation_and_sum μ ℱ X hX hNonneg r hr n
  rw [hP, hE, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk' =>
    hk k (Nat.le_of_lt_succ (Finset.mem_range.mp hk'))

/-- Source line 1552: `{max_{0≤k≤n} X_k ≥ r} = {T ≤ n}`. -/
theorem source_doob_max_event_eq_hit_time {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) :
    {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)} =
      {ω | sourceDoobHitTime X r ω ≤ n} := by
  rw [hit_le_eq_crossed, doobSource_crossed_eq_maximum]
  simp only [source_doob_proof_maximum_eq_sup']

/-- Source lines 1553–1567 (opening of item (ii)): the left inequality by
monotonicity; the infinite-moment case is immediate; with
`E(X_n^p) < ∞`, Jensen/submartingale gives `E(X_k^p) ≤ E(X_n^p)` and
`X*_n ∈ Lᵖ`; and item (i) gives `r P(X*_n ≥ r) ≤ E(X_n 1_{X*_n ≥ r})`. -/
theorem source_doob_lp_proof_opening
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (Finset.range (n + 1)).sup (fun k => ∫⁻ ω, ENNReal.ofReal (X k ω ^ p) ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ ∧
    ((∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) = ∞ →
      (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ∧
    (Integrable (fun ω => X n ω ^ p) μ →
      (∀ k ≤ n, Integrable (fun ω => X k ω ^ p) μ ∧ ∫ ω, X k ω ^ p ∂μ ≤ ∫ ω, X n ω ^ p ∂μ) ∧
      MemLp (doobFiniteMaximum X n) (ENNReal.ofReal p) μ) ∧
    (∀ r : ℝ, 0 < r → r * μ.real {ω | r ≤ doobFiniteMaximum X n ω} ≤
      ∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω} (fun _ => (1 : ℝ)) ω ∂μ) := by
  refine ⟨(doobSource_finite_moment_bounds μ ℱ X hX hNonneg n p hp).1, ?_, ?_, ?_⟩
  · intro htop
    rw [htop, ENNReal.mul_top (by
      have : 0 < (p / (p - 1)) ^ p :=
        Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) p
      exact (ENNReal.ofReal_pos.mpr this).ne')]
    exact le_top
  · intro hInt
    exact ⟨fun k hk => positive_submartingale_rpow_moment_mono μ ℱ X hX hNonneg p hp k n hk hInt,
      doob_finite_maximum_memLp μ ℱ X hX hNonneg p hp n hInt⟩
  · intro r hr
    have h := (doob_maximal_event_integral_bound μ ℱ X hX.1.adapted hNonneg hX r hr n
      (hX.integrable n)).1
    rwa [doobSource_crossed_eq_maximum] at h

/-- Footnote (lines 1561–1563), census target `tail-integral-general-U`,
under the regularity making Fubini–Tonelli applicable: `U` continuous on
`[0,∞)`, differentiable on `(0,∞)` with nonnegative locally integrable
derivative `U' = g`. Then in `[0,∞]`,
`E(U(|X|)) - U(0) = E ∫_0^{|X|} U'(r) dr = ∫_0^∞ U'(r) P(|X| ≥ r) dr`,
and the same identity holds in `ℝ` when `U(|X|)` is integrable. -/
theorem source_tail_integral_formula
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) (U g : ℝ → ℝ)
    (hUc : ContinuousOn U (Ici 0)) (hUd : ∀ t, 0 < t → HasDerivAt U (g t) t)
    (hg : ∀ t, 0 < t → 0 ≤ g t) (hgi : ∀ t, 0 < t → IntervalIntegrable g volume 0 t) :
    (∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r) ∧
    (∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ ∧
    (∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r) ∧
    (Integrable (fun ω => U |Z ω|) μ →
      (∫ ω, U |Z ω| ∂μ) - U 0 =
        (∫⁻ r in Ioi (0 : ℝ), μ {ω | r ≤ |Z ω|} * ENNReal.ofReal (g r)).toReal) := by
  have hftc : ∀ ω, U |Z ω| - U 0 = ∫ r in (0 : ℝ)..|Z ω|, g r := by
    intro ω
    rcases (abs_nonneg (Z ω)).eq_or_lt with h | h
    · rw [← h]; simp
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg _)
        (hUc.mono Icc_subset_Ici_self) (fun x hx => hUd x hx.1) (hgi _ h)).symm
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := fun ω => |Z ω|) (g := g) (ae_of_all _ fun ω => abs_nonneg _) hZ.abs hgi
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => hg t ht))
  have h12 : (∫⁻ ω, ENNReal.ofReal (U |Z ω| - U 0) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..|Z ω|, g r) ∂μ := by
    simp only [hftc]
  refine ⟨hftc, h12, hlayer, fun hInt => ?_⟩
  have hmono : MonotoneOn U (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hUc ?_ ?_
    · rw [interior_Ici]; exact fun x hx => (hUd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro x hx; rw [(hUd x hx).deriv]; exact hg x hx
  have hnn : 0 ≤ᵐ[μ] fun ω => U |Z ω| - U 0 := ae_of_all _ fun ω =>
    sub_nonneg.mpr (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _))
  rw [← h12.trans hlayer, ← integral_eq_lintegral_of_nonneg_ae hnn
    (hInt.sub (integrable_const _)).aestronglyMeasurable, integral_sub hInt (integrable_const _)]
  simp

private theorem maximum_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X) (n : ℕ) :
    Measurable (doobFiniteMaximum X n) := by
  induction n with
  | zero => exact ((hX 0).mono (ℱ.le 0)).measurable
  | succ n ih => exact ih.max ((hX (n + 1)).mono (ℱ.le (n + 1))).measurable

private theorem maximum_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) :
    0 ≤ᵐ[μ] doobFiniteMaximum X n := by
  filter_upwards [hNonneg 0] with ω hω
  exact hω.trans (doobSource_coordinate_le_maximum X ω 0 n (Nat.zero_le n))

private theorem ofReal_mul_indicator {Ω : Type*} (f : Ω → ℝ) (A : Set Ω) (ω : Ω) :
    ENNReal.ofReal (f ω) * A.indicator (fun _ => (1 : ℝ≥0∞)) ω =
      A.indicator (fun ω => ENNReal.ofReal (f ω)) ω := by
  by_cases h : ω ∈ A <;> simp [h]

/-- Source lines 1568–1571: multiplying the tail bound of item (i) by
`p r^{p-2}` and integrating over `r > 0`, in `[0,∞]`, where
`E(X_n 1_{X*_n ≥ r})` is the extended expectation of the nonnegative `X_n`
on the event. -/
theorem source_doob_weighted_tail_integrals
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * μ {ω | r ≤ doobFiniteMaximum X n ω} *
        ENNReal.ofReal (p * r ^ (p - 2)) ≤
      ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω, ENNReal.ofReal (X n ω) *
          {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) *
        ENNReal.ofReal (p * r ^ (p - 2)) := by
  have hY := maximum_measurable ℱ X hX.1 n
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have hA : MeasurableSet {ω | r ≤ doobFiniteMaximum X n ω} := measurableSet_le measurable_const hY
  have h := doob_finite_maximum_weighted_tail μ ℱ X hX hNonneg n r hr
  rw [withDensity_apply _ hA, ← lintegral_indicator hA] at h
  simp only [ofReal_mul_indicator]
  exact mul_le_mul_left h _

/-- Source lines 1573–1576: by Fubini–Tonelli both sides of the previous
display are expectations of integrals in `r`, and the inequality holds in
that form. -/
theorem source_doob_weighted_tail_tonelli
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) :
    (∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * μ {ω | r ≤ doobFiniteMaximum X n ω} *
        ENNReal.ofReal (p * r ^ (p - 2)) ∧
    (∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (X n ω) *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω, ENNReal.ofReal (X n ω) *
          {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) *
        ENNReal.ofReal (p * r ^ (p - 2)) ∧
    (∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ) ≤
      ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (X n ω) *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ := by
  have hY := maximum_measurable ℱ X hX.1 n
  have hXn : Measurable (X n) := ((hX.1 n).mono (ℱ.le n)).measurable
  have hind : Measurable (fun q : Ω × ℝ =>
      {ω | q.2 ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) q.1) := by
    simp only [Set.indicator_apply, mem_ofPred_eq]
    exact Measurable.ite (measurableSet_le measurable_snd (hY.comp measurable_fst))
      measurable_const measurable_const
  have hw : Measurable (fun q : Ω × ℝ => ENNReal.ofReal (p * q.2 ^ (p - 2))) :=
    ENNReal.measurable_ofReal.comp (Measurable.const_mul (Measurable.pow_const (f := fun q : Ω × ℝ => q.2) measurable_snd (p - 2)) p)
  have hswap1 := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun ω r => ENNReal.ofReal r *
      {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        ENNReal.ofReal (p * r ^ (p - 2)))
    (((ENNReal.measurable_ofReal.comp measurable_snd).mul hind).mul hw).aemeasurable
  have hswap2 := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun ω r => ENNReal.ofReal (X n ω) *
      {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        ENNReal.ofReal (p * r ^ (p - 2)))
    (((ENNReal.measurable_ofReal.comp (hXn.comp measurable_fst)).mul hind).mul hw).aemeasurable
  have h1 : (∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * μ {ω | r ≤ doobFiniteMaximum X n ω} *
        ENNReal.ofReal (p * r ^ (p - 2)) := by
    rw [hswap1]
    refine lintegral_congr fun r => ?_
    have hA : MeasurableSet {ω | r ≤ doobFiniteMaximum X n ω} :=
      measurableSet_le measurable_const hY
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _
      (measurable_const.indicator hA), lintegral_indicator_const hA, one_mul]
  have h2 : (∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (X n ω) *
        {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (p * r ^ (p - 2))) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω, ENNReal.ofReal (X n ω) *
          {ω | r ≤ doobFiniteMaximum X n ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) *
        ENNReal.ofReal (p * r ^ (p - 2)) := by
    rw [hswap2]
    exact lintegral_congr fun r => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact source_doob_weighted_tail_integrals μ ℱ X hX hNonneg n p

/-- Source line 1577: for `p > 1` (so `p - 1 > 0`), the elementary integrals
used to rewrite the Tonelli display. -/
theorem source_doob_power_integrals (p : ℝ) (hp : 1 < p) (x : ℝ) :
    (∀ r : ℝ, 0 < r → r * (p * r ^ (p - 2)) = p * r ^ (p - 1)) ∧
    (∫ r in (0 : ℝ)..x, p * r ^ (p - 1)) = x ^ p ∧
    (∫ r in (0 : ℝ)..x, (p - 1) * r ^ (p - 2)) = x ^ (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · have : r * r ^ (p - 2) = r ^ (p - 1) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hr, Real.rpow_one]
    rw [← this]; ring
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [show p - 1 + 1 = p by ring, Real.zero_rpow hp0, sub_zero]
    field_simp
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [show p - 2 + 1 = p - 1 by ring, Real.zero_rpow hp1, sub_zero]
    field_simp

/-- Source lines 1578–1585: `E ∫_0^{X*_n} p r^{p-1} dr ≤ p/(p-1)
E(X_n ∫_0^{X*_n} (p-1) r^{p-2} dr)`, i.e.
`E((X*_n)^p) ≤ p/(p-1) E(X_n (X*_n)^{p-1})`, in `[0,∞]`. -/
theorem source_doob_self_referent_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (∫⁻ ω, ENNReal.ofReal (∫ r in (0 : ℝ)..doobFiniteMaximum X n ω, p * r ^ (p - 1)) ∂μ) ≤
        ENNReal.ofReal (p / (p - 1)) * ∫⁻ ω, ENNReal.ofReal (X n ω *
          ∫ r in (0 : ℝ)..doobFiniteMaximum X n ω, (p - 1) * r ^ (p - 2)) ∂μ ∧
    (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
      ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ ω, ENNReal.ofReal (X n ω * doobFiniteMaximum X n ω ^ (p - 1)) ∂μ := by
  let Y := doobFiniteMaximum X n
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (X n ω))
  have hY := maximum_measurable ℱ X hX.1 n
  have hYμ := maximum_nonneg μ X hNonneg n
  have hYν : 0 ≤ᵐ[ν] Y := withDensity_absolutelyContinuous μ _ |>.ae_le hYμ
  have hmain := doob_queue_bound_implies_rpow_moment μ ν Y p hp hYμ hYν hY.aemeasurable
    hY.aemeasurable (fun r hr => doob_finite_maximum_weighted_tail μ ℱ X hX hNonneg n r hr)
  rw [doob_weighted_moment_eq_lintegral_product μ (X n) Y (p - 1) (hX.integrable n)
    (hNonneg n)] at hmain
  refine ⟨?_, hmain⟩
  have e1 : (fun ω => ENNReal.ofReal (∫ r in (0 : ℝ)..Y ω, p * r ^ (p - 1))) =ᵐ[μ]
      fun ω => ENNReal.ofReal (Y ω ^ p) := by
    filter_upwards [hYμ] with ω hω
    rw [(source_doob_power_integrals p hp (Y ω)).2.1]
  have e2 : (fun ω => ENNReal.ofReal (X n ω *
      ∫ r in (0 : ℝ)..Y ω, (p - 1) * r ^ (p - 2))) =ᵐ[μ]
      fun ω => ENNReal.ofReal (X n ω * Y ω ^ (p - 1)) := by
    filter_upwards [hYμ] with ω hω
    rw [(source_doob_power_integrals p hp (Y ω)).2.2]
  rw [lintegral_congr_ae e1, lintegral_congr_ae e2]
  exact hmain

/-- Source lines 1586–1592: Hölder's inequality with conjugate exponent
`p/(p-1)` gives `E(X_n (X*_n)^{p-1}) ≤ E(X_n^p)^{1/p} E((X*_n)^p)^{1-1/p}`
(in `[0,∞]`), and finally `E((X*_n)^p) ≤ (p/(p-1))^p E(X_n^p)`. -/
theorem source_doob_holder_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (∫⁻ ω, ENNReal.ofReal (X n ω * doobFiniteMaximum X n ω ^ (p - 1)) ∂μ) ≤
        (∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ^ (1 / p) *
          (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ^ (1 - 1 / p) ∧
    (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  refine ⟨?_, (doobSource_finite_moment_bounds μ ℱ X hX hNonneg n p hp).2⟩
  let Y := doobFiniteMaximum X n
  have hY := maximum_measurable ℱ X hX.1 n
  have hYμ := maximum_nonneg μ X hNonneg n
  have hXn : Measurable (X n) := ((hX.1 n).mono (ℱ.le n)).measurable
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun ω => ENNReal.ofReal (X n ω)) (g := fun ω => ENNReal.ofReal (Y ω ^ (p - 1)))
    (ENNReal.measurable_ofReal.comp hXn).aemeasurable
    (ENNReal.measurable_ofReal.comp (hY.pow_const _)).aemeasurable
  have hq : 1 / (p / (p - 1)) = 1 - 1 / p := by
    field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
  have e0 : (fun ω => ((fun ω => ENNReal.ofReal (X n ω)) *
      fun ω => ENNReal.ofReal (Y ω ^ (p - 1))) ω) =ᵐ[μ]
      fun ω => ENNReal.ofReal (X n ω * Y ω ^ (p - 1)) := by
    filter_upwards [hNonneg n] with ω hω
    simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul hω]
  have e1 : (fun ω => ENNReal.ofReal (X n ω) ^ p) =ᵐ[μ] fun ω => ENNReal.ofReal (X n ω ^ p) := by
    filter_upwards [hNonneg n] with ω hω
    exact ENNReal.ofReal_rpow_of_nonneg hω (by linarith)
  have e2 : (fun ω => ENNReal.ofReal (Y ω ^ (p - 1)) ^ (p / (p - 1))) =ᵐ[μ]
      fun ω => ENNReal.ofReal (Y ω ^ p) := by
    filter_upwards [hYμ] with ω hω
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hω _)
      (div_nonneg (by linarith) (by linarith)), ← Real.rpow_mul hω]
    congr 2; field_simp [show p - 1 ≠ 0 by linarith]
  rw [lintegral_congr_ae e0, lintegral_congr_ae e1, lintegral_congr_ae e2, hq] at hh
  exact hh

/-- Source lines 1593–1594, abstract form of the final division: if
`A ≤ c B^{1/p} A^{1-1/p}` with `A` finite then `A ≤ c^p B`. -/
theorem source_doob_division_step (A B c : ℝ≥0∞) (p : ℝ) (hp : 1 < p) (hA : A ≠ ∞)
    (h : A ≤ c * B ^ (1 / p) * A ^ (1 - 1 / p)) : A ≤ c ^ p * B := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne A 0 with h0 | h0
  · rw [h0]; exact bot_le
  have hsplit : A = A ^ (1 / p) * A ^ (1 - 1 / p) := by
    rw [← ENNReal.rpow_add _ _ h0 hA]; simp
  have hpos : A ^ (1 - 1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hA).ne'
  have hfin : A ^ (1 - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
      linarith) hA
  have hroot : A ^ (1 / p) ≤ c * B ^ (1 / p) := by
    have h' : A ^ (1 / p) * A ^ (1 - 1 / p) ≤ c * B ^ (1 / p) * A ^ (1 - 1 / p) :=
      hsplit.symm.le.trans h
    exact (ENNReal.mul_le_mul_iff_left hpos hfin).mp h'
  have := ENNReal.rpow_le_rpow hroot hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
  exact this

/-- Source lines 1586–1594 assembled as in the course: when
`E(X_n^p) < ∞`, `E((X*_n)^p)` is finite (since `X*_n ∈ Lᵖ`) and dividing the
Hölder bound by `E((X*_n)^p)^{1-1/p}` gives `(p/(p-1))^p E(X_n^p)`. -/
theorem source_doob_final_by_division
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hNonneg : ∀ j, 0 ≤ᵐ[μ] X j) (n : ℕ) (p : ℝ) (hp : 1 < p)
    (hfin : Integrable (fun ω => X n ω ^ p) μ) :
    (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≠ ∞ ∧
    (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hmem := doob_finite_maximum_memLp μ ℱ X hX hNonneg p hp n hfin
  have hYμ := maximum_nonneg μ X hNonneg n
  have hA : (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≠ ∞ := by
    have hi := hmem.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    have hi' : Integrable (fun ω => doobFiniteMaximum X n ω ^ p) μ :=
      hi.congr (by filter_upwards [hYμ] with ω hω; simp [Real.norm_eq_abs, abs_of_nonneg hω])
    exact hi'.lintegral_lt_top.ne
  obtain ⟨-, h1⟩ := source_doob_self_referent_bound μ ℱ X hX hNonneg n p hp
  have h2 := (source_doob_holder_step μ ℱ X hX hNonneg n p hp).1
  have hcomb := h1.trans (mul_le_mul_right h2 _)
  rw [← mul_assoc] at hcomb
  have := source_doob_division_step _ _ _ p hp hA hcomb
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (by linarith) (by linarith)) hp0.le] at this
  exact ⟨hA, this⟩

end ProSto.Martingales
