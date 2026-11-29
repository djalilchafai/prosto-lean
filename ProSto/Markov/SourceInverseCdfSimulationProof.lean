import ProSto.Markov.ConstructCmCountableStateReduction
import ProSto.Markov.ConstructCmIidSequenceUniversality

/-! Source proof of inversion sampling, Markov lines 1088–1101. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
namespace ProSto.Markov

/-- Countable-state reduction preserves every used mass and transition,
gives zero initial and incoming mass to unused codes, and normalizes every
extended row, including the rows at unused codes. -/
theorem inverse_sampling_zero_padding {E : Type*} [Countable E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ e : E ↪ ℕ, ∃ q : ℕ → ℝ≥0∞, ∃ R : ℕ → ℕ → ℝ≥0∞,
      (∀ x, q (e x) = ν x) ∧ (∀ x y, R (e x) (e y) = K x y) ∧
      (∀ j, j ∉ range e → q j = 0 ∧ ∀ x, R (e x) j = 0) ∧
      (∑' j, q j) = 1 ∧ ∀ i, ∑' j, R i j = 1 := by
  classical
  let : Encodable E := Encodable.ofCountable E
  let e : E ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  refine ⟨e, constructCmCodedMass ν, constructCmCodedTransition K,
    constructCmCodedMass_encode ν, constructCmCodedTransition_encode_encode K,
    ?_, tsum_constructCmCodedMass_eq_one ν hν, ?_⟩
  · intro j hj
    change j ∉ range (Encodable.encode : E → ℕ) at hj
    exact ⟨by simp [constructCmCodedMass,hj], fun x => by
      rw [show e x = Encodable.encode x by rfl, constructCmCodedTransition_encode_left]
      simp [constructCmCodedMass,hj]⟩
  · intro i
    by_cases hi : i ∈ range (Encodable.encode : E → ℕ)
    · obtain ⟨x,rfl⟩ := hi
      exact tsum_constructCmCodedTransition_row K hK x
    · simp [constructCmCodedTransition, hi]

/-- Choose the assigned endpoint values while retaining the actual
inverse-CDF sampler on the strict interior. -/
noncomputable def inverseSamplerWithEndpoints (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (a b : ℕ) (u : ↑unitInterval) : ℕ :=
  if u = 0 then a else if u = 1 then b else inverseCdfSamplerOnUnitInterval p hp u

private theorem interior_sampler_minimum (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (a b : ℕ) (u : ↑unitInterval) (h0 : 0 < u) (h1 : u < 1) :
    IsLeast {m | ENNReal.ofReal (u : ℝ) ≤ ∑ i ∈ Finset.range (m+1), p i}
      (inverseSamplerWithEndpoints p hp a b u) := by
  have h0' : 0 < (u : ℝ) := h0
  have h1' : (u : ℝ) < 1 := h1
  simp only [inverseSamplerWithEndpoints, h0.ne', h1.ne, ↓reduceIte,
    inverseCdfSamplerOnUnitInterval, inverseCdfSamplerFromMass, h0', h1', ↓reduceDIte]
  exact ⟨inverseCdfThresholdIndex_reaches p _ hp (ENNReal.ofReal_pos.mpr h0') (ENNReal.ofReal_lt_one.mpr h1'),
    fun m hm => inverseCdfThresholdIndex_le_of_reaches p _ hp _ _ m hm⟩

/-- The initial sampler and each transition-row sampler select exactly
the first index whose cumulative mass is greater than or equal to u. -/
theorem inverse_sampling_initial_row_minima (ν : ℕ → ℝ≥0∞) (hν : ∑' i, ν i = 1)
    (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (f₀ f₁ : ℕ) (g₀ g₁ : ℕ → ℕ) (x : ℕ) (u : ↑unitInterval) (h0 : 0 < u) (h1 : u < 1) :
    IsLeast {m | ENNReal.ofReal (u : ℝ) ≤ ∑ i ∈ Finset.range (m+1), ν i}
      (inverseSamplerWithEndpoints ν hν f₀ f₁ u) ∧
    IsLeast {m | ENNReal.ofReal (u : ℝ) ≤ ∑ i ∈ Finset.range (m+1), K x i}
      (inverseSamplerWithEndpoints (K x) (hK x) (g₀ x) (g₁ x) u) :=
  ⟨interior_sampler_minimum _ _ _ _ _ h0 h1, interior_sampler_minimum _ _ _ _ _ h0 h1⟩

/-- All endpoint assignments give measurable samplers with the same
uniform pushforward as the prescribed mass, and the chosen values at 0 and 1. -/
theorem inverse_sampling_endpoint_law (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (a b : ℕ) :
    let s := inverseSamplerWithEndpoints p hp a b
    s 0 = a ∧ s 1 = b ∧ Measurable s ∧
    (volume : Measure ↑unitInterval).map s = inverseCdfMassLaw p := by
  have hm : Measurable (inverseCdfSamplerOnUnitInterval p hp) :=
    (measurable_inverseCdfSamplerFromMass p hp).comp measurable_subtype_coe
  have hs : Measurable (inverseSamplerWithEndpoints p hp a b) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const hm)
  have he : inverseSamplerWithEndpoints p hp a b =ᵐ[(volume : Measure ↑unitInterval)]
      inverseCdfSamplerOnUnitInterval p hp := by
    filter_upwards [volume.ae_ne (0 : ↑unitInterval), volume.ae_ne (1 : ↑unitInterval)] with u h0 h1
    simp [inverseSamplerWithEndpoints,h0,h1]
  exact ⟨by simp [inverseSamplerWithEndpoints], by simp [inverseSamplerWithEndpoints], hs,
    (Measure.map_congr he).trans (map_inverseCdfSamplerOnUnitInterval_eq_massLaw p hp)⟩

/-- These are generalized inverses: being below a given index is equivalent
to the threshold being below its cumulative distribution value. -/
theorem inverse_sampling_generalized_inverse (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (a b : ℕ) (u : ↑unitInterval) (h0 : 0 < u) (h1 : u < 1) (m : ℕ) :
    inverseSamplerWithEndpoints p hp a b u ≤ m ↔
      ENNReal.ofReal (u : ℝ) ≤ ∑ i ∈ Finset.range (m+1), p i := by
  have h := interior_sampler_minimum p hp a b u h0 h1
  refine ⟨fun hl => h.1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)), fun hr => h.2 hr⟩
  exact Finset.range_mono (Nat.succ_le_succ hl)

/-- The sampler's fibers partition the entire unit interval. In the interior
the zeroth cell ends at the first cumulative mass and each successive cell
is left-open and right-closed. Every cell has the prescribed uniform mass. -/
theorem inverse_sampling_interval_partition (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1) (a b : ℕ) :
    let s := inverseSamplerWithEndpoints p hp a b
    (∀ u, ∃! m, s u = m) ∧
    (∀ u : ↑unitInterval, 0 < u → u < 1 →
      (s u = 0 ↔ ENNReal.ofReal (u : ℝ) ≤ p 0) ∧
      ∀ m, s u = m+1 ↔ (∑ i ∈ Finset.range (m+1), p i) < ENNReal.ofReal (u : ℝ) ∧
        ENNReal.ofReal (u : ℝ) ≤ ∑ i ∈ Finset.range (m+2), p i) ∧
    ∀ m, (volume : Measure ↑unitInterval) {u | s u = m} = p m := by
  intro s
  refine ⟨fun u => ⟨s u, rfl, fun _ hy => hy.symm⟩, ?_, ?_⟩
  · intro u h0 h1
    have h := inverse_sampling_generalized_inverse p hp a b u h0 h1
    refine ⟨by simpa [s] using h 0, fun m => ?_⟩
    change inverseSamplerWithEndpoints p hp a b u = m+1 ↔ _
    rw [← not_le, ← h m, ← h (m+1)]
    omega
  · intro m
    obtain ⟨_, _, hm, hl⟩ := inverse_sampling_endpoint_law p hp a b
    have he := congrArg (fun μ : Measure ℕ => μ {m}) hl
    rw [Measure.map_apply hm (measurableSet_singleton m)] at he
    exact he.trans Measure.sum_smul_dirac_singleton

/-- Applying inversion to the initial distribution and to each row supplies
both uniform laws, permitting four independently prescribed endpoint choices. -/
theorem inverse_sampling_initial_row_laws (ν : ℕ → ℝ≥0∞) (hν : ∑' i, ν i = 1)
    (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (f₀ f₁ : ℕ) (g₀ g₁ : ℕ → ℕ) :
    let f := inverseSamplerWithEndpoints ν hν f₀ f₁
    let g := fun x => inverseSamplerWithEndpoints (K x) (hK x) (g₀ x) (g₁ x)
    f 0 = f₀ ∧ f 1 = f₁ ∧ (volume : Measure ↑unitInterval).map f = inverseCdfMassLaw ν ∧
    ∀ x, g x 0 = g₀ x ∧ g x 1 = g₁ x ∧
      (volume : Measure ↑unitInterval).map (g x) = inverseCdfMassLaw (K x) := by
  have hf := inverse_sampling_endpoint_law ν hν f₀ f₁
  refine ⟨hf.1, hf.2.1, hf.2.2.2, fun x => ?_⟩
  have hg := inverse_sampling_endpoint_law (K x) (hK x) (g₀ x) (g₁ x)
  exact ⟨hg.1, hg.2.1, hg.2.2.2⟩

/-- With any endpoint assignments, applying inversion successively to an iid
uniform sequence gives the Markov product probability for every finite word. -/
theorem inverse_sampling_recursion_word_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℕ → ℝ≥0∞) (hν : ∑' i, ν i = 1)
    (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (f₀ f₁ : ℕ) (g₀ g₁ : ℕ → ℕ) (U : ℕ → Ω → ↑unitInterval)
    (hm : ∀ n, Measurable (U n)) (hi : iIndepFun U μ)
    (hl : ∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ)
    (X : ℕ → Ω → ℕ) (hinit : ∀ ω, X 0 ω = inverseSamplerWithEndpoints ν hν f₀ f₁ (U 0 ω))
    (hstep : ∀ n ω, X (n+1) ω =
      inverseSamplerWithEndpoints (K (X n ω)) (hK (X n ω)) (g₀ (X n ω)) (g₁ (X n ω)) (U (n+1) ω))
    (n : ℕ) (w : Fin (n+1) → ℕ) :
    μ {ω | ∀ i : Fin (n+1), X i ω = w i} =
      ν (w 0) * ∏ i : Fin n, K (w ⟨i.val, by omega⟩) (w ⟨i.val+1, by omega⟩) := by
  have avoid (k : ℕ) (t : ↑unitInterval) : ∀ᵐ ω ∂μ, U k ω ≠ t :=
    ((hl k).ae_iff (p := fun u => u ≠ t) (by fun_prop)).mpr (volume.ae_ne t)
  have equalPath : ∀ᵐ ω ∂μ, ∀ k, X k ω = constructCmStateOnIid ν hν K hK U ω k := by
    filter_upwards [ae_all_iff.mpr (fun k => avoid k 0), ae_all_iff.mpr (fun k => avoid k 1)] with ω h0 h1
    intro k
    induction k with
    | zero =>
      rw [hinit]
      simp only [inverseSamplerWithEndpoints, h0 _, h1 _, ↓reduceIte]
      rfl
    | succ k ih =>
      rw [hstep, ih]
      simp only [inverseSamplerWithEndpoints, h0 _, h1 _, ↓reduceIte]
      rfl
  have ev : {ω | ∀ i : Fin (n+1), X i ω = w i} =ᵐ[μ]
      {ω | constructCmHistoryOnIid ν hν K hK U ω n = w} := by
    filter_upwards [equalPath] with ω he
    apply propext
    change (∀ i : Fin (n+1), X i ω = w i) ↔ (fun i : Fin (n+1) => constructCmStateOnIid ν hν K hK U ω i) = w
    simp only [he, funext_iff]
  rw [measure_congr ev]
  exact constructCmHistoryOnIid_singleton_probability μ ν hν K hK U hm hi (fun k => (hl k).map_eq) n w

end ProSto.Markov
