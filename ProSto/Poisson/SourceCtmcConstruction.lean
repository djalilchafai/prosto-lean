import ProSto.Poisson.CtmcSourceAllTimesClock
import ProSto.Poisson.SourcePoissonResidualPath

/-! Source bindings for `ch-poisson.tex`, section «Chaînes de Markov à temps
continu : construction», lines 1415–1453.

Model (the source's data, lines 1415–1421): a sequence `Z : ℕ → Ω → E` on a
countable state space (the embedded chain; no property of `Z` beyond
measurability is needed for the statements below, so they hold in particular
for the Markov chain of the source), positive rates `rate : E → ℝ`, and the
clock array `A : E × ℕ → Ω → ℝ`, where `A (z, k)` is the source variable
`E^{(z)}_{k+1}`, with `A (z,k) ~ Exp(rate z)`, the whole array independent and
independent of `Z`. The source's jump times are
`T_n = E^{(Z_0)}_1+⋯+E^{(Z_{n-1})}_n`, i.e. the arrival sums of the selected
waits `sourceCtmcWait Z A k = A (Z k, k)`; the explosion time is the
`[0,∞]`-valued sum of all selected waits; `N_t` is the source counting map
`sourcePoissonCount`; `X_t = Z_{N_t}` is `sourceCtmcState`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
  [MeasurableSingletonClass E]

/-- The source jump time `T_n` (with `T_0 = 0`). -/
def sourceCtmcJumpTime (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) n

/-- The source explosion time `T_∞ ∈ ℝ₊ ∪ {∞}`, the sum of all selected waits. -/
def sourceCtmcExplosionTime (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  nonExplosionTotalTime (sourceCtmcHolding Z A) ω

/-- The source count `N_t`. -/
def sourceCtmcCount (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  sourcePoissonCount (fun k => sourceCtmcWait Z A k ω) t

/-- Lines 1422–1424: `T_0 = 0` and `T_n = E^{(Z_0)}_1+⋯+E^{(Z_{n-1})}_n` for `n ≥ 1`
(Lean `A (Z k, k)` is the source `E^{(Z_k)}_{k+1}`). -/
theorem source_ctmc_jump_times_formula (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (ω : Ω) :
    sourceCtmcJumpTime Z A 0 ω = 0 ∧
      ∀ n, 1 ≤ n → sourceCtmcJumpTime Z A n ω = ∑ k ∈ Finset.range n, A (Z k ω, k) ω := by
  refine ⟨by simp [sourceCtmcJumpTime, sourcePoissonArrival], fun n _ => ?_⟩
  rfl

/-- Lines 1425–1428: conditionally on `{Z_0=z_0,…,Z_n=z_n}` (an event of positive
probability), the selected waits `E^{(Z_0)}_1,…,E^{(Z_n)}_{n+1}` are independent
with laws `Exp(λ(z_0)),…,Exp(λ(z_n))` (their joint conditional law is the product
law), and `T_{n+1}` is their sum. -/
theorem source_ctmc_conditional_wait_law (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (n : ℕ) (z : Fin (n + 1) → E) (hpos : P {ω | ∀ i : Fin (n + 1), Z i ω = z i} ≠ 0) :
    HasLaw (fun ω (i : Fin (n + 1)) => sourceCtmcWait Z A i ω)
        (Measure.pi (fun i : Fin (n + 1) => expMeasure (rate (z i))))
        (P[| {ω | ∀ i : Fin (n + 1), Z i ω = z i}]) ∧
      ∀ ω, sourceCtmcJumpTime Z A (n + 1) ω = ∑ i : Fin (n + 1), sourceCtmcWait Z A i ω := by
  refine ⟨?_, fun ω => ?_⟩
  · set H : Set Ω := {ω | ∀ i : Fin (n + 1), Z i ω = z i} with hHdef
    have hHeq : H = sourceCtmcHistory (m := n + 1) Z ⁻¹' {z} := by
      ext ω; simp [hHdef, sourceCtmcHistory, funext_iff]
    have hhist : Measurable (sourceCtmcHistory (m := n + 1) Z) :=
      measurable_pi_iff.mpr (fun i => hZ i.val)
    have hHm : MeasurableSet H := by rw [hHeq]; exact hhist (measurableSet_singleton z)
    have hWm : Measurable (fun ω (i : Fin (n + 1)) => sourceCtmcWait Z A i ω) :=
      measurable_pi_iff.mpr (fun i => sourceCtmcWait_measurable Z hZ A hA i.val)
    have hFm : Measurable (sourceCtmcFixedWaitVector (m := n + 1) A z) :=
      measurable_pi_iff.mpr (fun i => hA _)
    have hFlaw := sourceCtmc_fixed_history_wait_law P A rate hlaw hiA z
    have hind := sourceCtmc_history_fixed_wait_independent P Z hZ A hZA z
    refine ⟨hWm.aemeasurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hWm hB, cond_apply hHm]
    have hset : H ∩ (fun ω (i : Fin (n + 1)) => sourceCtmcWait Z A i ω) ⁻¹' B =
        sourceCtmcHistory (m := n + 1) Z ⁻¹' {z} ∩ sourceCtmcFixedWaitVector A z ⁻¹' B := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, hHdef, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, sourceCtmcHistory, funext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : (fun i : Fin (n + 1) => sourceCtmcWait Z A i ω) =
            sourceCtmcFixedWaitVector A z ω := by
          funext i; simp [sourceCtmcWait, sourceCtmcFixedWaitVector, h1 i]
        rwa [← this]
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : (fun i : Fin (n + 1) => sourceCtmcWait Z A i ω) =
            sourceCtmcFixedWaitVector A z ω := by
          funext i; simp [sourceCtmcWait, sourceCtmcFixedWaitVector, h1 i]
        rwa [this]
    rw [hset, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton z) hB,
      ← hHeq, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
    rw [← Measure.map_apply hFm hB, hFlaw.map_eq]
  · simp [sourceCtmcJumpTime, sourcePoissonArrival, Fin.sum_univ_eq_sum_range
      (fun i => sourceCtmcWait Z A i ω)]

/-- Positivity of the selected waits, almost surely. -/
theorem sourceCtmc_selected_waits_pos (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P, ∀ k, 0 < sourceCtmcWait Z A k ω :=
  sourceCtmc_waits_positive_ae P Z A rate hr hlaw

/-- Pathwise bracket characterization below the explosion time. -/
theorem sourcePoissonCount_eq_iff_bracket_of_lt (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (t : ℝ) (ht : 0 ≤ t) (K : ℕ) (hK : t < sourcePoissonArrival w K) (m : ℕ) :
    sourcePoissonCount w t = m ↔
      sourcePoissonArrival w m ≤ t ∧ t < sourcePoissonArrival w (m + 1) := by
  classical
  let p : ℕ → Prop := fun j => t < sourcePoissonArrival w (j+1) ∨
    (j = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1))
  have hex : ∃ j, p j := by
    by_cases h : ∃ j, t < sourcePoissonArrival w (j+1)
    · exact h.imp fun _ hj => Or.inl hj
    · exact ⟨0, Or.inr ⟨rfl, by simpa using h⟩⟩
  have hcount : sourcePoissonCount w t = Nat.find hex := by
    unfold sourcePoissonCount
    apply Nat.find_congr'
    intro j
    rfl
  have hmono := sourcePoissonArrival_strictMono w hp
  have hsome : ∃ j, t < sourcePoissonArrival w (j+1) := by
    rcases K with _ | K
    · simp [sourcePoissonArrival] at hK; linarith
    · exact ⟨K, hK⟩
  have hp_iff : ∀ j, p j ↔ t < sourcePoissonArrival w (j+1) := by
    intro j
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · obtain ⟨j', hj'⟩ := hsome; exact absurd hj' (h j')
    · exact Or.inl
  rw [hcount, Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (hp_iff m).mp h1⟩
    rcases m with _ | m
    · simp [sourcePoissonArrival, ht]
    · have := h2 m (Nat.lt_succ_self m)
      rw [hp_iff] at this
      exact le_of_not_gt this
  · rintro ⟨h1, h2⟩
    refine ⟨(hp_iff m).mpr h2, fun j hj hpj => ?_⟩
    rw [hp_iff] at hpj
    have : sourcePoissonArrival w (j+1) ≤ sourcePoissonArrival w m :=
      hmono.monotone (by omega)
    linarith

/-- The explosion time dominates every jump time (waits nonnegative). -/
theorem sourceCtmc_jumpTime_le_explosion (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (ω : Ω)
    (hp : ∀ k, 0 ≤ sourceCtmcWait Z A k ω) (n : ℕ) :
    ENNReal.ofReal (sourceCtmcJumpTime Z A n ω) ≤ sourceCtmcExplosionTime Z A ω := by
  rcases n with _ | n
  · simp [sourceCtmcJumpTime, sourcePoissonArrival]
  · unfold sourceCtmcExplosionTime nonExplosionTotalTime
    refine le_trans ?_ (le_iSup _ n)
    unfold sourceCtmcJumpTime sourcePoissonArrival nonExplosionPartialTime sourceCtmcHolding
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]

/-- The explosion time is the supremum of the jump times (waits nonnegative). -/
theorem sourceCtmc_explosion_eq_iSup (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (ω : Ω)
    (hp : ∀ k, 0 ≤ sourceCtmcWait Z A k ω) :
    sourceCtmcExplosionTime Z A ω = ⨆ n, ENNReal.ofReal (sourceCtmcJumpTime Z A n ω) := by
  apply le_antisymm
  · unfold sourceCtmcExplosionTime nonExplosionTotalTime
    apply iSup_le
    intro n
    refine le_trans (le_of_eq ?_) (le_iSup _ (n + 1))
    unfold sourceCtmcJumpTime sourcePoissonArrival nonExplosionPartialTime sourceCtmcHolding
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]
  · exact iSup_le (sourceCtmc_jumpTime_le_explosion Z A ω hp)

/-- Lines 1429–1433: almost surely the jump times are strictly increasing, and for
every real `t` with `0 ≤ t < sup_n T_n = T_∞` there is a unique integer `N_t` with
`T_{N_t} ≤ t < T_{N_t+1}`; equivalently the source count satisfies
`N_t = n` on `{T_n ≤ t < T_{n+1}}`. -/
theorem source_ctmc_jump_times_strictMono_unique_count (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P, StrictMono (fun n => sourceCtmcJumpTime Z A n ω) ∧
      sourceCtmcExplosionTime Z A ω = ⨆ n, ENNReal.ofReal (sourceCtmcJumpTime Z A n ω) ∧
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω →
        (∃! n : ℕ, sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) ∧
        ∀ n : ℕ, (sourceCtmcCount Z A t ω = n ↔
          sourceCtmcJumpTime Z A n ω ≤ t ∧ t < sourceCtmcJumpTime Z A (n + 1) ω) := by
  filter_upwards [sourceCtmc_selected_waits_pos P Z A rate hr hlaw] with ω hω
  have hsup := sourceCtmc_explosion_eq_iSup Z A ω (fun k => (hω k).le)
  refine ⟨sourcePoissonArrival_strictMono _ hω, hsup, fun t ht hlt => ?_⟩
  have hK : ∃ K, t < sourceCtmcJumpTime Z A K ω := by
    rw [hsup, lt_iSup_iff] at hlt
    obtain ⟨K, hK⟩ := hlt
    refine ⟨K, ?_⟩
    by_contra hle
    push Not at hle
    exact absurd hK (not_lt.mpr (ENNReal.ofReal_le_ofReal hle))
  obtain ⟨K, hK⟩ := hK
  have hiff := sourcePoissonCount_eq_iff_bracket_of_lt _ hω t ht K hK
  refine ⟨⟨_, (hiff _).mp rfl, fun n hn => ((hiff n).mpr hn).symm⟩, hiff⟩

/-- Lines 1434–1436: below the explosion time, almost surely
`N_t = ∑_{n≥1} 1_{T_n ≤ t}` (sum in `[0,∞]`, no summability convention). -/
theorem source_ctmc_count_eq_indicator_sum (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω →
      (sourceCtmcCount Z A t ω : ℝ≥0∞) =
        ∑' n : ℕ, if sourceCtmcJumpTime Z A (n + 1) ω ≤ t then (1 : ℝ≥0∞) else 0 := by
  filter_upwards [source_ctmc_jump_times_strictMono_unique_count P Z A rate hr hlaw]
    with ω hω
  obtain ⟨hmono, -, hcount⟩ := hω
  intro t ht hlt
  obtain ⟨-, hiff⟩ := hcount t ht hlt
  set N := sourceCtmcCount Z A t ω
  have hb := (hiff N).mp rfl
  have hind : ∀ n : ℕ, (sourceCtmcJumpTime Z A (n + 1) ω ≤ t ↔ n < N) := by
    intro n
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : sourceCtmcJumpTime Z A (N + 1) ω ≤ sourceCtmcJumpTime Z A (n + 1) ω :=
        hmono.monotone (by omega)
      linarith [hb.2]
    · intro h
      have : sourceCtmcJumpTime Z A (n + 1) ω ≤ sourceCtmcJumpTime Z A N ω :=
        hmono.monotone (by omega)
      linarith [hb.1]
  simp_rw [hind]
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
    simp only [Finset.mem_range] at hn; simp [hn])]
  rw [Finset.sum_congr rfl (fun n hn => by
    simp only [Finset.mem_range] at hn; simp [hn] : ∀ n ∈ Finset.range N,
      (if n < N then (1 : ℝ≥0∞) else 0) = 1)]
  simp

/-- Lines 1438–1441: `T_∞ = sup_n T_n = lim_n T_n = ∑_{n≥1} E^{(Z_{n-1})}_n`
almost surely (in `[0,∞]`). -/
theorem source_ctmc_explosion_time_formulas (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    ∀ᵐ ω ∂P,
      sourceCtmcExplosionTime Z A ω = ⨆ n, ENNReal.ofReal (sourceCtmcJumpTime Z A n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (sourceCtmcJumpTime Z A n ω)) atTop
        (𝓝 (sourceCtmcExplosionTime Z A ω)) ∧
      sourceCtmcExplosionTime Z A ω = ∑' k : ℕ, ENNReal.ofReal (A (Z k ω, k) ω) := by
  filter_upwards [sourceCtmc_selected_waits_pos P Z A rate hr hlaw] with ω hω
  have hsup := sourceCtmc_explosion_eq_iSup Z A ω (fun k => (hω k).le)
  have hmono : Monotone (fun n => ENNReal.ofReal (sourceCtmcJumpTime Z A n ω)) :=
    fun m n hmn => ENNReal.ofReal_le_ofReal
      ((sourcePoissonArrival_strictMono _ hω).monotone hmn)
  refine ⟨hsup, ?_, ?_⟩
  · rw [hsup]; exact tendsto_atTop_iSup hmono
  · rw [hsup, ENNReal.tsum_eq_iSup_nat]
    congr 1; funext n
    unfold sourceCtmcJumpTime sourcePoissonArrival
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => (hω k).le)]
    rfl

/-- Lines 1442–1444: `T_∞` is a random variable with values in `ℝ₊ ∪ {∞}`, and for
every `t` the variable `X_t` (defined from `N_t`) is measurable. -/
theorem source_ctmc_explosion_time_measurable
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) :
    Measurable (sourceCtmcExplosionTime Z A) ∧
      ∀ t : ℝ≥0, Measurable (fun ω => sourceCtmcState Z A t ω) := by
  refine ⟨?_, fun t => ?_⟩
  · unfold sourceCtmcExplosionTime nonExplosionTotalTime nonExplosionPartialTime
    exact Measurable.iSup (fun n => Finset.measurable_sum _
      (fun k _ => sourceCtmcHolding_measurable Z hZ A hA k))
  · have hN : Measurable (fun ω => sourcePoissonCount (fun k => sourceCtmcWait Z A k ω) t) :=
      (measurable_sourcePoissonCount t).comp
        (measurable_pi_iff.mpr (fun k => sourceCtmcWait_measurable Z hZ A hA k))
    have hF : Measurable (fun q : Ω × ℕ => Z q.2 q.1) :=
      measurable_from_prod_countable_left (fun n => hZ n)
    exact hF.comp (measurable_id.prodMk hN)

/-- Lines 1445–1447: `X_t = Z_{N_t}`; in particular, almost surely, `X_t = Z_n` on
`{T_n ≤ t < T_{n+1}}` for every `t < T_∞`. -/
theorem source_ctmc_state_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (A : E × ℕ → Ω → ℝ) (rate : E → ℝ) (hr : ∀ z, 0 < rate z)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) :
    (∀ (t : ℝ≥0) ω, sourceCtmcState Z A t ω = Z (sourceCtmcCount Z A t ω) ω) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (n : ℕ), ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω →
      sourceCtmcJumpTime Z A n ω ≤ t → (t : ℝ) < sourceCtmcJumpTime Z A (n + 1) ω →
        sourceCtmcState Z A t ω = Z n ω := by
  refine ⟨fun t ω => rfl, ?_⟩
  filter_upwards [source_ctmc_jump_times_strictMono_unique_count P Z A rate hr hlaw]
    with ω hω
  obtain ⟨-, -, hcount⟩ := hω
  intro t n hlt h1 h2
  have := ((hcount t t.2 hlt).2 n).mpr ⟨h1, h2⟩
  change Z (sourceCtmcCount Z A t ω) ω = Z n ω
  rw [this]

/-- Lines 1448–1449: `X_t` is defined for every real `t ≥ 0` (i.e. almost surely
every `t ≥ 0` lies in `[0,T_∞)`) iff there is almost surely no explosion,
`P(T_∞ = ∞) = 1`. -/
theorem source_ctmc_defined_everywhere_iff_nonexplosion (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → E) (hZ : ∀ k, Measurable (Z k))
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω) ↔
      P {ω | sourceCtmcExplosionTime Z A ω = ∞} = 1 := by
  have hpt : ∀ ω, (∀ t : ℝ≥0, ENNReal.ofReal t < sourceCtmcExplosionTime Z A ω) ↔
      sourceCtmcExplosionTime Z A ω = ∞ := by
    intro ω
    constructor
    · intro h
      by_contra hne
      have := h ((sourceCtmcExplosionTime Z A ω).toNNReal)
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hne] at this
      exact lt_irrefl _ this
    · intro h t
      rw [h]; exact ENNReal.ofReal_lt_top
  simp_rw [hpt]
  have hm := (source_ctmc_explosion_time_measurable Z hZ A hA).1
  rw [ae_iff_measure_eq (p := fun ω => sourceCtmcExplosionTime Z A ω = ∞)
    (hm (measurableSet_singleton ∞)).nullMeasurableSet, measure_univ]

end ProSto.Poisson
end
