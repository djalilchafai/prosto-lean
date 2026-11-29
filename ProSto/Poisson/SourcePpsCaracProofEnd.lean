import ProSto.Poisson.PpsCharacterizationFullSourceTheorem
import ProSto.Poisson.PpsCharacterizationSourceToPoissonMarginals
import ProSto.Poisson.PpsCharacterizationActualPathLaw
import ProSto.Poisson.PpsCharacterizationJumpEventEquivalence

/-!
# End of the proof of `pps-carac` (ch-poisson.tex 891–935)

Thin source-faithful bindings of the printed steps of the proof of the
characterization theorem of the simple Poisson process:

* (ii)⇒(iii) from the exact zero/one increment atoms `e^{-λε}`, `e^{-λε}λε`;
* (iii)⇒(ii): uniform `o(ε)` for `m ≥ 2` jumps, finite convolution
  `p_m(t+ε)=∑_{n≤m} P(N_{t+ε}-N_t=n) p_{m-n}(t)`, uniform right quotient, the
  left quotient obtained at base time `t-ε`, derivatives/ODE, initial values,
  Poisson marginals, shifted process again satisfying (iii), hence (ii);
* (ii)⇒(i): the increments fix the trajectory law and the process is the
  counting process of its own iid exponential inter-hitting times;
  `T_k = inf {t ≥ 0 : N_t ≥ k}` (literal infimum, `⊤` if never reached) and
  the displayed event identity; joint law of jump times from increments and
  conversely.

Source hypotheses: `N : Ω → ℝ → ℕ` measurable at each time `t ≥ 0`, `N_0 = 0`
a.s., a.s. nondecreasing and right-continuous paths on `ℝ₊`, `λ > 0`.
Each endpoint only uses the hypotheses it needs (dropping hypotheses is a
generalization). Negative times are unconstrained.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-! ## (ii) ⇒ (iii), lines 891–893 -/

/-- Lines 891–893: under (ii), `P(N_{t+ε}-N_t=0)=e^{-λε}` and
`P(N_{t+ε}-N_t=1)=e^{-λε}λε` for every `t ≥ 0`, `ε > 0`, and (iii) follows. -/
theorem source_pps_carac_ii_implies_iii_atoms
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hII : PpsSourcePoissonIncrements P N rate) :
    (∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      (P {ω | N ω (t+ε) - N ω t = 0}).toReal = Real.exp (-rate*ε) ∧
      (P {ω | N ω (t+ε) - N ω t = 1}).toReal = Real.exp (-rate*ε) * (rate*ε)) ∧
    PpsSourceInfinitesimalBernoulli P N rate := by
  refine ⟨fun t ε ht hε => ⟨?_, ?_⟩,
    pps_source_poisson_increments_implies_infinitesimal P N rate hr hII⟩
  · simpa using pps_source_poisson_increment_atom_probability P N rate hr hII t ε ht hε 0
  · simpa using pps_source_poisson_increment_atom_probability P N rate hr hII t ε ht hε 1

/-! ## (iii) ⇒ (ii), lines 895–918 -/

/-- Lines 895–901 (first part): property (iii) gives, uniformly in `t ≥ 0`,
`P(N_{t+ε}-N_t=m)=o(ε)` as `ε→0⁺` for every `m ≥ 2` (and even for the
aggregate event `{N_{t+ε}-N_t ≥ 2}`). -/
theorem source_pps_carac_iii_multi_jump_littleO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) :
    (∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      |(P {ω | 2 ≤ N ω (t+ε) - N ω t}).toReal / ε| < η) ∧
    ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      |(P {ω | N ω (t+ε) - N ω t = m}).toReal / ε| < η := by
  have hmulti := pps_multi_jump_event_uniform_littleO_of_property_iv P
    (ppsSourceClampedIncrement N) rate (measurable_ppsSourceClampedIncrement N hN)
    (pps_sourceIV_clampedIncrement P N rate hIII.2)
  have hagg : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      |(P {ω | 2 ≤ N ω (t+ε) - N ω t}).toReal / ε| < η := by
    intro η hη
    filter_upwards [hmulti η hη, self_mem_nhdsWithin] with ε hε hεpos
    have hε0 : 0 < ε := hεpos
    intro t ht
    have h := hε t ht
    simpa [ppsIncrementMultiProbability, ppsSourceClampedIncrement, max_eq_left ht,
      max_eq_left hε0.le] using h
  refine ⟨hagg, fun m hm η hη => ?_⟩
  filter_upwards [hagg η hη, self_mem_nhdsWithin] with ε hε hεpos
  have hε0 : 0 < ε := hεpos
  intro t ht
  have hle : (P {ω | N ω (t+ε) - N ω t = m}).toReal ≤
      (P {ω | 2 ≤ N ω (t+ε) - N ω t}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω (h : N ω (t+ε) - N ω t = m) => by
        change 2 ≤ N ω (t+ε) - N ω t; omega)
  have h0 : 0 ≤ (P {ω | N ω (t+ε) - N ω t = m}).toReal := ENNReal.toReal_nonneg
  have h := hε t ht
  rw [abs_of_nonneg (div_nonneg h0 hε0.le)]
  rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hε0.le)] at h
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle hε0.le) h

/-- Lines 895–901 (second part): with `p_k(t)=P(N_t=k)`, for every `m ≥ 1`,
`t ≥ 0`, `ε > 0`, `p_m(t+ε)=∑_{n=0}^m P(N_{t+ε}-N_t=n) p_{m-n}(t)`. -/
theorem source_pps_carac_iii_finite_convolution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate)
    (m : ℕ) (hm : 1 ≤ m) (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    (P {ω | N ω (t+ε) = m}).toReal =
      ∑ n ∈ Finset.range (m+1),
        (P {ω | N ω (t+ε) - N ω t = n}).toReal * (P {ω | N ω t = m - n}).toReal := by
  have h := pps_process_grouped_convolution_of_source_hypotheses P N hN hzero hmono
    (pps_adjacent_independence_of_finite_families P N hIII.1) t ε ht hε m hm
  have hs := sum_range_eq_zero_one_and_tail m hm (fun n =>
    (P {ω | N ω (t+ε) - N ω t = n}).toReal * (P {ω | N ω t = m - n}).toReal)
  rw [hs]
  simpa [ppsRealCountAtomProbability, ppsRealIncrementAtomProbability] using h

/-- Lines 902–905: uniformly in `t ≥ 0`,
`(p_m(t+ε)-p_m(t))/ε = -λ p_m(t) + λ p_{m-1}(t) + o(1)` as `ε → 0⁺`, `m ≥ 1`. -/
theorem source_pps_carac_iii_right_quotient
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) (m : ℕ) (hm : 1 ≤ m) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      |((P {ω | N ω (t+ε) = m}).toReal - (P {ω | N ω t = m}).toReal) / ε -
        (-rate * (P {ω | N ω t = m}).toReal + rate * (P {ω | N ω t = m-1}).toReal)| < η :=
  pps_process_positive_count_right_quotient P N rate m hm hN hzero hmono
    (pps_adjacent_independence_of_finite_families P N hIII.1) hIII.2

/-- Lines 906–911: the same uniform property expressed at base time `t-ε`
(for `t > 0`, eventually `ε < t`) gives the left quotient
`(p_m(t)-p_m(t-ε))/ε = -λ p_m(t-ε) + λ p_{m-1}(t-ε) + o(1)`. -/
theorem source_pps_carac_iii_left_quotient
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) (m : ℕ) (hm : 1 ≤ m)
    (t : ℝ) (ht : 0 < t) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < t ∧
      |((P {ω | N ω t = m}).toReal - (P {ω | N ω (t-ε) = m}).toReal) / ε -
        (-rate * (P {ω | N ω (t-ε) = m}).toReal +
          rate * (P {ω | N ω (t-ε) = m-1}).toReal)| < η := by
  intro η hη
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < t :=
    nhdsWithin_le_nhds (Iio_mem_nhds ht)
  filter_upwards [source_pps_carac_iii_right_quotient P N rate hN hzero hmono hIII m hm η hη,
    hlt] with ε hq hεt
  refine ⟨hεt, ?_⟩
  have h := hq (t-ε) (by linarith)
  simpa only [sub_add_cancel] using h

/-- The explicit Poisson marginal formula `e^{-λt}(λt)^m/m!`. -/
def sourcePpsMarginal (rate t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-rate*t) * (rate*t)^m / (m.factorial : ℝ)

theorem sourcePpsMarginal_hasDerivAt_succ (rate t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => sourcePpsMarginal rate s (k+1))
      (-rate * sourcePpsMarginal rate t (k+1) + rate * sourcePpsMarginal rate t k) t := by
  have h1 : HasDerivAt (fun s => Real.exp (-rate*s)) (Real.exp (-rate*t) * (-rate)) t := by
    have := ((hasDerivAt_id t).const_mul (-rate)).exp
    simpa using this
  have h2 : HasDerivAt (fun s => (rate*s)^(k+1)) (((k+1 : ℕ) : ℝ) * (rate*t)^k * rate) t := by
    have := (hasDerivAt_pow (k+1) (rate*t)).comp t ((hasDerivAt_id t).const_mul rate)
    exact this.congr_deriv (by simp)
  have h := (h1.mul h2).div_const ((k+1).factorial : ℝ)
  unfold sourcePpsMarginal
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem sourcePpsMarginal_hasDerivAt_zero (rate t : ℝ) :
    HasDerivAt (fun s => sourcePpsMarginal rate s 0) (-rate * sourcePpsMarginal rate t 0) t := by
  have := ((hasDerivAt_id t).const_mul (-rate)).exp
  unfold sourcePpsMarginal
  simpa [mul_comm] using this

/-- Lines 912–918: under (iii), for every `t > 0` the map `t ↦ p_m(t)` is
differentiable with `p'_m = -λ p_m + λ p_{m-1}` (`m ≥ 1`) and
`p'_0 = -λ p_0`; the initial conditions imposed by `N_0=0` are `p_0(0)=1`,
`p_m(0)=0` (`m ≥ 1`); `p_m(t)=e^{-λt}(λt)^m/m!` for every `t ≥ 0`, i.e.
`N_t ∼ Poi(λt)`; every shifted process `(N_{s+t}-N_s)_t` again satisfies
(iii); and (ii) holds. -/
theorem source_pps_carac_iii_ode_and_conclusion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) :
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => (P {ω | N ω s = m}).toReal)
        (-rate * (P {ω | N ω t = m}).toReal + rate * (P {ω | N ω t = m-1}).toReal) t) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => (P {ω | N ω s = 0}).toReal)
        (-rate * (P {ω | N ω t = 0}).toReal) t) ∧
    (P {ω | N ω 0 = 0}).toReal = 1 ∧ (∀ m : ℕ, 1 ≤ m → (P {ω | N ω 0 = m}).toReal = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m : ℕ,
      (P {ω | N ω t = m}).toReal = Real.exp (-rate*t) * (rate*t)^m / (m.factorial : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → HasLaw (fun ω => N ω t) (poissonMeasure (Real.toNNReal (rate*t))) P) ∧
    (∀ s : ℝ, 0 ≤ s → PpsSourceInfinitesimalBernoulli P (ppsShiftedProcess N s) rate) ∧
    PpsSourcePoissonIncrements P N rate := by
  have hmarg := pps_process_has_poisson_marginals P N rate hN hzero hmono
    (pps_adjacent_independence_of_finite_families P N hIII.1) hIII.2
  have hII := pps_source_infinitesimal_implies_poisson_increments P N rate hr hN hmono hIII
  -- eventual identification with the explicit formula near any `t > 0`
  have hev (m : ℕ) (t : ℝ) (ht : 0 < t) :
      (fun s => (P {ω | N ω s = m}).toReal) =ᶠ[𝓝 t] fun s => sourcePpsMarginal rate s m := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hmarg s (le_of_lt hs) m
  refine ⟨?_, ?_, ?_, ?_, hmarg, ?_, ?_, hII⟩
  · intro m hm t ht
    obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have h := (sourcePpsMarginal_hasDerivAt_succ rate t k).congr_of_eventuallyEq (hev (k+1) t ht)
    rw [hmarg t ht.le (k+1), hmarg t ht.le (k+1-1)]
    simpa [sourcePpsMarginal] using h
  · intro t ht
    have h := (sourcePpsMarginal_hasDerivAt_zero rate t).congr_of_eventuallyEq (hev 0 t ht)
    rw [hmarg t ht.le 0]
    simpa [sourcePpsMarginal] using h
  · simpa using hmarg 0 le_rfl 0
  · intro m hm
    rw [hmarg 0 le_rfl m]
    simp [zero_pow (by omega : m ≠ 0)]
  · intro t ht
    have h := hII.2 0 t le_rfl ht
    simp only [sub_zero] at h
    refine h.congr ?_
    filter_upwards [hzero] with ω hω
    simp [hω]
  · intro s hs
    exact ⟨pps_shifted_finite_families_independent P N s hs hmono hIII.1,
      pps_shifted_first_order_bounds P N rate s hs hmono hIII.2⟩

/-! ## (ii) ⇒ (i), lines 920–935 -/

/-- Lines 920–923: (ii) specifies the trajectory law (it is the law of the
counting process of iid `Exp(λ)` waits), and the process is necessarily the
counting process of property (i). -/
theorem source_pps_carac_ii_implies_i_path_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    HasLaw (fun ω (t : ℝ≥0) => N ω (t : ℝ)) (sourcePoissonProcessLaw rate) P ∧
    PpsSourceCounting P N rate :=
  ⟨pps_source_poisson_increments_actual_path_law P N rate hr hN hzero hmono hII,
    pps_source_poisson_increments_implies_counting P N rate hr hN hzero hmono hcont hII⟩

/-- The literal jump times `T_k = inf {t ≥ 0 : N_t ≥ k}` of a path
(`⊤` if the level is never reached), line 926. -/
def sourcePpsJumpTime {Ω : Type*} (N : Ω → ℝ → ℕ) (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  PpsFirstHitTime.firstHitTime (fun t : ℝ≥0 => N ω (t : ℝ)) k

/-- Lines 924–932: for every `n ≥ 1` and all reals `0 ≤ t_1, …, t_n` (in
particular `0=t_0<t_1<⋯<t_n`), almost surely
`{T_1 ≤ t_1, …, T_n ≤ t_n, T_{n+1} > t_n} = {N_{t_i} ≥ i, 1≤i≤n, N_{t_n}=n}`,
with the literal infima `T_k`. -/
theorem source_pps_carac_jump_event_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℕ)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (n : ℕ) (hn : 1 ≤ n) (time : Fin n → ℝ≥0) :
    ∀ᵐ ω ∂P, ((∀ i : Fin n, sourcePpsJumpTime N (i.val+1) ω ≤ (time i : WithTop ℝ≥0)) ∧
        (time ⟨n-1, by omega⟩ : WithTop ℝ≥0) < sourcePpsJumpTime N (n+1) ω) ↔
      ((∀ i : Fin n, i.val + 1 ≤ N ω (time i : ℝ)) ∧ N ω (time ⟨n-1, by omega⟩ : ℝ) = n) := by
  filter_upwards [hmono, hcont] with ω hm hc
  exact PpsCharacterizationJumpEventEquivalence.firstJumpEvent_at_iff_gridCounts_at_of_rightContinuous
    (fun t : ℝ≥0 => N ω (t : ℝ)) time (by omega)
    (pps_nonnegative_path_monotone (N ω) hm) (pps_nonnegative_path_rightContinuous (N ω) hc)

/-- Lines 933–935: the event identity transfers probabilities, so the joint
law of the jump times is deduced from the joint law of the increments: the
probability of the jump-time event equals that of the count event; under (ii)
the successive differences `T_{k+1}-T_k` of the literal infima are a.s. finite,
measurable versions of them are iid `Exp(λ)` and rebuild `N`; conversely (i)
gives back (ii) (“et réciproquement”). -/
theorem source_pps_carac_jump_law_from_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) :
    (∀ (n : ℕ) (hn : 1 ≤ n) (time : Fin n → ℝ≥0),
      P {ω | (∀ i : Fin n, sourcePpsJumpTime N (i.val+1) ω ≤ (time i : WithTop ℝ≥0)) ∧
        (time ⟨n-1, by omega⟩ : WithTop ℝ≥0) < sourcePpsJumpTime N (n+1) ω} =
      P {ω | (∀ i : Fin n, i.val + 1 ≤ N ω (time i : ℝ)) ∧
        N ω (time ⟨n-1, by omega⟩ : ℝ) = n}) ∧
    (PpsSourcePoissonIncrements P N rate →
      (∀ i, HasLaw (ppsSourceRecoveredWait N i) (expMeasure rate) P) ∧
      iIndepFun (ppsSourceRecoveredWait N) P ∧
      (∀ᵐ ω ∂P, ∀ i : ℕ, ppsSourceRecoveredWait N i ω =
        ENNReal.toReal (sourcePpsJumpTime N (i+1) ω) -
        ENNReal.toReal (sourcePpsJumpTime N i ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        N ω t = sourcePoissonCount (fun i => ppsSourceRecoveredWait N i ω) t)) ∧
    (PpsSourceCounting P N rate → PpsSourcePoissonIncrements P N rate) := by
  refine ⟨fun n hn time => measure_congr ?_, fun hII => ?_,
    pps_source_counting_implies_poisson_increments P N rate hr⟩
  · filter_upwards [source_pps_carac_jump_event_identity P N hmono hcont n hn time] with ω hω
    exact propext hω
  · have h := pps_carac_actual_recovered_clock_full_source P N rate hr hN hzero hmono hcont hII
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

end ProSto.Poisson
