import ProSto.Markov.SourceWrightFisherMarkov
import ProSto.Markov.FiniteSourceRecurrentCapture
import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.DirichletSourceStoppedExpectation
import ProSto.Markov.NaturalPositivePaths
import ProSto.Markov.SourceInjectiveMarkovImages
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Wright–Fisher chain without mutation: frequency chain, absorption,
extinction time, martingale limit and absorption probabilities,
`ch-markov.tex` lines 4313–4340.

Every result is stated for an arbitrary source Markov chain `S` (any
probability space, any initial law) whose transition matrix is the
Wright–Fisher binomial matrix `P(x,y) = C(d,y) (x/d)^y (1-x/d)^(d-y)`,
here with `d = N`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory NNReal
noncomputable section
namespace ProSto.Markov

variable {N : ℕ} [NeZero N]

/-- The binomial transition matrix, entrywise. -/
theorem source_wrightFisherRow_singleton (x y : Fin (N+1)) :
    wrightFisherRow x {y} = ENNReal.ofReal ((N.choose y.val : ℝ) * ((x.val : ℝ) / N) ^ y.val *
      (1 - (x.val : ℝ) / N) ^ (N - y.val)) := by
  have hpre : (Fin.val : Fin (N+1) → ℕ) ⁻¹' {y.val} = {y} := by ext z; simp [Fin.ext_iff]
  rw [← hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    wrightFisherRow_binomial, binomial_singleton]
  rfl

private lemma row_zero (y : Fin (N+1)) :
    wrightFisherRow (0 : Fin (N+1)) {y} = if y = 0 then 1 else 0 := by
  rw [source_wrightFisherRow_singleton]
  by_cases hy : y = 0
  · subst hy; simp
  · have h : y.val ≠ 0 := fun h => hy (Fin.ext h)
    simp [hy, zero_pow h]

private lemma row_last : wrightFisherRow (Fin.last N) {Fin.last N} = 1 := by
  rw [source_wrightFisherRow_singleton]
  simp

private lemma row_to_zero_pos (x : Fin (N+1)) (hx : x ≠ Fin.last N) :
    0 < wrightFisherRow x {0} := by
  rw [source_wrightFisherRow_singleton]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.sub_zero, ENNReal.ofReal_pos]
  apply pow_pos
  have hxN : x.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
    (fun h => hx (Fin.ext (by simp [h])))
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [sub_pos, div_lt_one hN]
  exact_mod_cast hxN

/-- The interior states are transient: each reaches the absorbing state `0`,
which never leads back. -/
theorem source_wrightFisher_interior_transient (K : Fin (N+1) → Fin (N+1) → ℝ≥0∞)
    (hr : ∀ z, ∑' y, K z y = 1) (hK : ∀ x y, K x y = wrightFisherRow x {y})
    (x : Fin (N+1)) (h0 : x ≠ 0) (hN : x ≠ Fin.last N) :
    sourceStateTransient K hr x := by
  have hpow : ∀ n y, countableKernelPower K n 0 y = if y = 0 then 1 else 0 := by
    intro n
    induction n with
    | zero => intro y; simp [countableKernelPower, eq_comm]
    | succ n ih =>
      intro y
      change (∑' z, countableKernelPower K n 0 z * K z y) = _
      simp [ih, hK, row_zero]
  exact canonical_oneWayAccessibility_transient_source K hr x 0
    ⟨1, one_pos, by rw [countableKernelPower_one, hK]; exact row_to_zero_pos x hN⟩
    (by rintro ⟨n, -, hn⟩; rw [hpow, ite_eq_right_iff.mpr (fun h => absurd h h0)] at hn; exact lt_irrefl _ hn)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lines 4325–4327: the extinction time `T = inf {n : X_n ∈ {0,d}}` is a
stopping time of the natural filtration, almost surely finite. -/
theorem source_wrightFisher_extinction_time (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    IsStoppingTime (sourceMarkovProcessFiltration S)
      (fun ω => sourcePathFirstHit {0, Fin.last N} (S.trajectory ω)) ∧
    ∀ᵐ ω ∂S.measure, sourcePathFirstHit {0, Fin.last N} (S.trajectory ω) < ⊤ := by
  refine ⟨sourceMarkovProcess_firstHit_stopping S _, ?_⟩
  filter_upwards [finite_source_recurrent_capture_ae S] with ω hω
  obtain ⟨n, hn⟩ := hω
  have hmem : S.trajectory ω n ∈ ({0, Fin.last N} : Set (Fin (N+1))) := by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    have ht := source_wrightFisher_interior_transient S.transition S.transition_row_sum hK _ h.1 h.2
    exact (ne_of_lt ht) hn
  exact lt_top_iff_ne_top.mpr fun ht => ((sourcePathFirstHit_eq_top_iff _ _).mp ht) ⟨n, hmem⟩

/-- `0` and `d` are absorbing along almost every actual path. -/
theorem source_wrightFisher_absorbing_paths (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    (∀ᵐ ω ∂S.measure, ∀ n m : ℕ, S.trajectory ω n = 0 → S.trajectory ω (n+m) = 0) ∧
    (∀ᵐ ω ∂S.measure, ∀ n m : ℕ, S.trajectory ω n = Fin.last N →
      S.trajectory ω (n+m) = Fin.last N) := by
  refine ⟨(source_closedSet_and_absorbingState_paths S).2 0 ?_,
    (source_closedSet_and_absorbingState_paths S).2 (Fin.last N) ?_⟩
  · rw [hK, row_zero]; simp
  · rw [hK, row_last]

/-- Lines 4313–4314: absorption by `0` (resp. `d`) is the extinction of the
type A (resp. B): almost surely, the chain hits `0` iff from some generation
on there is no A individual any more, and it hits `d` iff from some
generation on there is no B individual (`d - X_m = 0`). -/
theorem source_wrightFisher_absorption_extinction (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    (∀ᵐ ω ∂S.measure, (∃ n, S.trajectory ω n = 0) ↔
      ∃ n, ∀ m ≥ n, (S.trajectory ω m).val = 0) ∧
    (∀ᵐ ω ∂S.measure, (∃ n, S.trajectory ω n = Fin.last N) ↔
      ∃ n, ∀ m ≥ n, N - (S.trajectory ω m).val = 0) := by
  obtain ⟨h0, hN⟩ := source_wrightFisher_absorbing_paths S hK
  refine ⟨?_, ?_⟩
  · filter_upwards [h0] with ω hω
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp [hω n k hn]
    · rintro ⟨n, hn⟩
      exact ⟨n, Fin.ext (by simpa using hn n le_rfl)⟩
  · filter_upwards [hN] with ω hω
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp [hω n k hn]
    · rintro ⟨n, hn⟩
      refine ⟨n, Fin.ext ?_⟩
      have := hn n le_rfl
      have hle : (S.trajectory ω n).val ≤ N := Nat.lt_succ_iff.mp (S.trajectory ω n).isLt
      simp only [Fin.val_last]
      omega

/-- The grid `{0/d, 1/d, …, d/d} ⊂ [0,1]` of possible binomial parameters. -/
abbrev wrightFisherGrid (N : ℕ) [NeZero N] : Type :=
  Set.range (wrightFisherFrequency (N := N))

instance : Countable (wrightFisherGrid N) :=
  Set.countable_coe_iff.mpr (Set.finite_range _).countable

theorem wrightFisherFrequency_injective : Function.Injective (wrightFisherFrequency (N := N)) := by
  intro x y h
  have h' : (x.val : ℝ) / N = (y.val : ℝ) / N := congrArg Subtype.val h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [div_left_inj' hN] at h'
  exact Fin.ext (by exact_mod_cast h')

/-- Lines 4314–4316: `X/d` is a Markov chain on `{0/d,…,d/d} ⊂ [0,1]`, on the
same probability space, and the next count `X_{n+1} = d p_{n+1}` has, given
`p_n = p`, the binomial law `Bin(d, p)`: the chain describes the evolution of
the parameter of a binomial law of size `d`. -/
theorem source_wrightFisher_frequency_chain (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    ∃ T : SourceMarkovProcess Ω (wrightFisherGrid N), T.measure = S.measure ∧
      T.trajectory = (fun ω n => ⟨wrightFisherFrequency (S.trajectory ω n), _, rfl⟩) ∧
      (∀ ω n, ((T.trajectory ω n : unitInterval) : ℝ) = ((S.trajectory ω n).val : ℝ) / N) ∧
      ∀ x y : Fin (N+1), T.transition ⟨wrightFisherFrequency x, x, rfl⟩
        ⟨wrightFisherFrequency y, y, rfl⟩ = Bin(N, wrightFisherFrequency x) {y.val} := by
  let f : Fin (N+1) → wrightFisherGrid N := fun x => ⟨wrightFisherFrequency x, x, rfl⟩
  have hf : Function.Injective f := fun x y h =>
    wrightFisherFrequency_injective (congrArg Subtype.val h)
  obtain ⟨T, hT, htr, hK'⟩ := injective_image_original_chain S f hf
  refine ⟨T, hT, htr, fun ω n => by rw [htr]; rfl, fun x y => ?_⟩
  change T.transition (f x) (f y) = _
  have hpre : f ⁻¹' {f y} = {y} := by ext z; simp [hf.eq_iff]
  rw [hK', hpre, source_transitionRowMeasure_singleton, hK]
  have hpre' : (Fin.val : Fin (N+1) → ℕ) ⁻¹' {y.val} = {y} := by ext z; simp [Fin.ext_iff]
  rw [← hpre', ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    wrightFisherRow_binomial]

/-- The terminal variable `X_∞`: the limit process of the count martingale. -/
def wrightFisherTerminal (S : SourceMarkovProcess Ω (Fin (N+1))) : Ω → ℝ :=
  (sourceMarkovProcessFiltration S).limitProcess
    (fun n ω => ((S.trajectory ω n).val : ℝ)) S.measure

private lemma unifIntegrable_of_uniform_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (f : ℕ → α → ℝ) (C : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hC : ∀ n x, ‖f n x‖ ≤ C) : UnifIntegrable f p μ := by
  have hu := unifIntegrable_iff.mp (unifIntegrable_const (μ := μ) (ι := ℕ) hp hp' (memLp_const (C : ℝ)))
  refine unifIntegrable_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, fun i s hμs => le_trans (eLpNorm_mono (hf i).restrict fun x => ?_) (h i s hμs)⟩
  rw [Real.norm_eq_abs C]
  exact (hC i x).trans (le_abs_self C)

/-- Lines 4335–4340, the terminal-variable part. The count process is a
bounded martingale; it converges almost surely and in every `L^p`,
`1 ≤ p < ∞`, to the bounded variable `X_∞`, which takes only the values `0`
and `d`; `{X_∞ = d}` is (a.s.) the event of absorption by `d`, `{X_∞ = 0}`
that of absorption by `0`; and for every state `x`,
`E(X_∞ ; X_0 = x) = E(X_0 ; X_0 = x) = x P(X_0 = x)`, while
`d P(X_∞ = d, X_0 = x) = x P(X_0 = x)`. -/
theorem source_wrightFisher_terminal (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    let X := fun n ω => ((S.trajectory ω n).val : ℝ)
    let L := wrightFisherTerminal S
    Martingale X (sourceMarkovProcessFiltration S) S.measure ∧
    (∀ n ω, 0 ≤ X n ω ∧ X n ω ≤ N) ∧
    StronglyMeasurable L ∧
    (∀ᵐ ω ∂S.measure, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → MemLp L p S.measure ∧
      Tendsto (fun n => eLpNorm (X n - L) p S.measure) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂S.measure, L ω = 0 ∨ L ω = N) ∧
    (∀ᵐ ω ∂S.measure, L ω = N ↔ ∃ n, S.trajectory ω n = Fin.last N) ∧
    (∀ᵐ ω ∂S.measure, L ω = 0 ↔ ∃ n, S.trajectory ω n = 0) ∧
    ∀ x : Fin (N+1),
      (∫ ω in {ω | S.trajectory ω 0 = x}, L ω ∂S.measure) =
        ∫ ω in {ω | S.trajectory ω 0 = x}, X 0 ω ∂S.measure ∧
      (∫ ω in {ω | S.trajectory ω 0 = x}, X 0 ω ∂S.measure) =
        (x.val : ℝ) * S.measure.real {ω | S.trajectory ω 0 = x} ∧
      (N : ℝ) * S.measure.real ({ω | L ω = N} ∩ {ω | S.trajectory ω 0 = x}) =
        (x.val : ℝ) * S.measure.real {ω | S.trajectory ω 0 = x} := by
  intro X L
  let := S.probability
  let F := sourceMarkovProcessFiltration S
  have hmart : Martingale X F S.measure := wrightFisher_chain_martingale S hK
  have hXm (n : ℕ) : StronglyMeasurable (X n) := (hmart.1 n).mono (F.le n)
  have hbd (n : ℕ) (ω : Ω) : 0 ≤ X n ω ∧ X n ω ≤ N :=
    ⟨Nat.cast_nonneg _, by
      show ((S.trajectory ω n).val : ℝ) ≤ N
      exact_mod_cast Nat.lt_succ_iff.mp (S.trajectory ω n).isLt⟩
  have hnorm (n : ℕ) (ω : Ω) : ‖X n ω‖ ≤ N := by
    rw [Real.norm_of_nonneg (hbd n ω).1]; exact (hbd n ω).2
  have hL1 (n : ℕ) : eLpNorm (X n) 1 S.measure ≤ ((N : ℝ≥0) : ℝ≥0∞) := by
    refine (eLpNorm_le_of_ae_bound (C := N) (hXm n).aestronglyMeasurable
      (Eventually.of_forall (hnorm n))).trans ?_
    simp
  have hconv : ∀ᵐ ω ∂S.measure, Tendsto (fun n => X n ω) atTop (𝓝 (L ω)) :=
    hmart.submartingale.ae_tendsto_limitProcess hL1
  have hLm : StronglyMeasurable L := Filtration.stronglyMeasurable_limit_process'
  obtain ⟨hT0, hTN⟩ := source_wrightFisher_absorbing_paths S hK
  have hfin := (source_wrightFisher_extinction_time S hK).2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- Pathwise identification of the limit on a full-measure set.
  have hkey : ∀ᵐ ω ∂S.measure, (L ω = 0 ∨ L ω = N) ∧
      (L ω = N ↔ ∃ n, S.trajectory ω n = Fin.last N) ∧
      (L ω = 0 ↔ ∃ n, S.trajectory ω n = 0) := by
    filter_upwards [hconv, hT0, hTN, hfin] with ω hc h0 hN hf
    have hlim (z : Fin (N+1)) (n : ℕ) (habs : ∀ m, S.trajectory ω (n+m) = z) :
        L ω = z.val := by
      refine tendsto_nhds_unique hc (tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp [X, habs k]
    have hL0 (n : ℕ) (h : S.trajectory ω n = 0) : L ω = 0 := by
      simpa using hlim 0 n (fun m => h0 n m h)
    have hLN (n : ℕ) (h : S.trajectory ω n = Fin.last N) : L ω = N := by
      simpa using hlim (Fin.last N) n (fun m => hN n m h)
    have hex : ∃ n, S.trajectory ω n ∈ ({0, Fin.last N} : Set (Fin (N+1))) := by
      by_contra hne
      exact (ne_of_lt hf) ((sourcePathFirstHit_eq_top_iff _ _).mpr hne)
    obtain ⟨n, hn⟩ := hex
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with hn | hn
    · have := hL0 n hn
      refine ⟨Or.inl this, ⟨fun h => absurd (this.symm.trans h) hN0.symm, ?_⟩,
        ⟨fun _ => ⟨n, hn⟩, fun _ => this⟩⟩
      rintro ⟨k, hk⟩; exact absurd ((hL0 n hn).symm.trans (hLN k hk)) hN0.symm
    · have := hLN n hn
      refine ⟨Or.inr this, ⟨fun _ => ⟨n, hn⟩, fun _ => this⟩,
        ⟨fun h => absurd (h.symm.trans this) hN0.symm, ?_⟩⟩
      rintro ⟨k, hk⟩; exact absurd ((hL0 k hk).symm.trans (hLN n hn)) hN0.symm
  have hLbd : ∀ᵐ ω ∂S.measure, ‖L ω‖ ≤ N := by
    filter_upwards [hkey] with ω h
    rcases h.1 with h | h <;> rw [h] <;> simp
  refine ⟨hmart, hbd, hLm, hconv, fun p hp hp' => ?_, hkey.mono fun _ h => h.1,
    hkey.mono fun _ h => h.2.1, hkey.mono fun _ h => h.2.2, fun x => ?_⟩
  · have hLp : MemLp L p S.measure := MemLp.of_bound hLm.aestronglyMeasurable N hLbd
    exact ⟨hLp, tendsto_Lp_finite_of_tendsto_ae hp hp' (fun n => (hXm n).aestronglyMeasurable) hLp
      (unifIntegrable_of_uniform_bound hp hp' X N (fun n => (hXm n).aestronglyMeasurable) hnorm) hconv⟩
  · let A := {ω | S.trajectory ω 0 = x}
    have hA0 : MeasurableSet[F 0] A :=
      sourceMarkovProcess_coordinate_adapted S 0 (measurableSet_singleton x)
    have hA : MeasurableSet A := F.le 0 _ hA0
    -- martingale: constant set integrals, then dominated convergence
    have hconst (n : ℕ) : (∫ ω in A, X n ω ∂S.measure) = ∫ ω in A, X 0 ω ∂S.measure :=
      (hmart.setIntegral_eq (Nat.zero_le n) hA0).symm
    have htend : Tendsto (fun n => ∫ ω in A, X n ω ∂S.measure) atTop
        (𝓝 (∫ ω in A, L ω ∂S.measure)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (N : ℝ))
        (fun n => (hXm n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hnorm n)) (ae_restrict_of_ae hconv)
    have h1 : (∫ ω in A, L ω ∂S.measure) = ∫ ω in A, X 0 ω ∂S.measure := by
      simp only [hconst] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have h2 : (∫ ω in A, X 0 ω ∂S.measure) = (x.val : ℝ) * S.measure.real A := by
      rw [setIntegral_congr_fun hA (g := fun _ => (x.val : ℝ)) (fun ω hω => by
        simp only [X]; rw [show S.trajectory ω 0 = x from hω]), setIntegral_const, smul_eq_mul,
        mul_comm]
    have hE : MeasurableSet {ω | L ω = N} := hLm.measurable (measurableSet_singleton _)
    have h3 : (∫ ω in A, L ω ∂S.measure) =
        (N : ℝ) * S.measure.real ({ω | L ω = N} ∩ A) := by
      have hae : L =ᵐ[S.measure.restrict A] {ω | L ω = N}.indicator (fun _ => (N : ℝ)) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hkey] with ω h
        rcases h.1 with h | h
        · rw [Set.indicator_of_notMem (by simp [h, hN0.symm]), h]
        · rw [Set.indicator_of_mem (by simp [h]), h]
      rw [integral_congr_ae hae, integral_indicator_const _ hE, measureReal_restrict_apply hE,
        smul_eq_mul, mul_comm]
    exact ⟨h1, h2, by rw [← h3, h1, h2]⟩

private lemma real_to_ennreal {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω} {c : ℝ}
    (hc : 0 ≤ c) (h : μ.real s = c * μ.real t) : μ s = ENNReal.ofReal c * μ t := by
  rw [← ofReal_measureReal (μ := μ) (s := s), h, ENNReal.ofReal_mul hc, ofReal_measureReal]

/-- Lines 4327–4329, 4329 and 4339–4340: the probability `a_A(x)` that the
chain started at `x` is absorbed by `d` (extinction of B) is `x/d`, and by
symmetry the probability `a_B(x)` of absorption by `0` is `(d-x)/d`. Stated
both jointly for an arbitrary initial law and conditionally on `X_0 = x`. -/
theorem source_wrightFisher_absorption_probabilities (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) (x : Fin (N+1)) :
    let A := {ω | S.trajectory ω 0 = x}
    let absA := {ω | ∃ n, S.trajectory ω n = Fin.last N}
    let absB := {ω | ∃ n, S.trajectory ω n = 0}
    S.measure (absA ∩ A) = ENNReal.ofReal ((x.val : ℝ) / N) * S.measure A ∧
    S.measure (absB ∩ A) = ENNReal.ofReal (((N : ℝ) - x.val) / N) * S.measure A ∧
    (S.measure A ≠ 0 →
      S.measure[absA | A] = ENNReal.ofReal ((x.val : ℝ) / N) ∧
      S.measure[absB | A] = ENNReal.ofReal (((N : ℝ) - x.val) / N)) := by
  intro A absA absB
  let := S.probability
  obtain ⟨-, -, hLm, -, -, -, hLA, hLB, hx⟩ := source_wrightFisher_terminal S hK
  obtain ⟨-, -, hmain⟩ := hx x
  set L := wrightFisherTerminal S
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have hA : MeasurableSet A :=
    (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton x)
  have hE : MeasurableSet {ω | L ω = N} := hLm.measurable (measurableSet_singleton _)
  have hAeq : absA ∩ A =ᵐ[S.measure] {ω | L ω = N} ∩ A := by
    refine EventuallyEqSet.inter ?_ (ae_eq_refl A)
    filter_upwards [hLA] with ω h
    exact propext h.symm
  have hBeq : absB ∩ A =ᵐ[S.measure] A \ {ω | L ω = N} := by
    have hBL : ∀ᵐ ω ∂S.measure, (ω ∈ absB) ↔ ¬ L ω = N := by
      filter_upwards [hLA, hLB, (source_wrightFisher_terminal S hK).2.2.2.2.2.1] with ω ha hb h01
      change (∃ n, _) ↔ _
      rw [← hb]
      have h01' : L ω = 0 ∨ L ω = N := h01
      rcases h01' with h | h
      · rw [h]; exact ⟨fun _ e => hN0 e.symm, fun _ => rfl⟩
      · rw [h]; exact ⟨fun e => absurd e hN0, fun e => absurd rfl e⟩
    filter_upwards [hBL] with ω h
    change (ω ∈ absB ∧ ω ∈ A) = (ω ∈ A ∧ ¬ L ω = N)
    rw [h, and_comm]
  have hrealA : S.measure.real ({ω | L ω = N} ∩ A) = ((x.val : ℝ) / N) * S.measure.real A := by
    field_simp
    linarith [hmain]
  have hjA : S.measure (absA ∩ A) = ENNReal.ofReal ((x.val : ℝ) / N) * S.measure A := by
    rw [measure_congr hAeq]
    exact real_to_ennreal (div_nonneg (Nat.cast_nonneg _) hNpos.le) hrealA
  have hjB : S.measure (absB ∩ A) = ENNReal.ofReal (((N : ℝ) - x.val) / N) * S.measure A := by
    rw [measure_congr hBeq]
    apply real_to_ennreal (div_nonneg (by linarith) hNpos.le)
    have hsplit := measureReal_inter_add_sdiff (μ := S.measure) (s := A) hE
    rw [Set.inter_comm] at hsplit
    have : S.measure.real (A \ {ω | L ω = N}) = S.measure.real A - (x.val : ℝ) / N * S.measure.real A := by
      linarith [hrealA]
    rw [this]; field_simp
  refine ⟨hjA, hjB, fun hpos => ?_⟩
  have hfin : S.measure A ≠ ⊤ := measure_ne_top _ _
  constructor
  · rw [cond_apply hA, Set.inter_comm, hjA, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hpos hfin, mul_one]
  · rw [cond_apply hA, Set.inter_comm, hjB, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hpos hfin, mul_one]

/-- Lines 4337–4339: conditionally on `X_0 = x`, the law of `X_∞` is
`a_A(x) δ_d + (1 - a_A(x)) δ_0` with `a_A(x)` the absorption probability by
`d`, and `x = E^x(X_0) = E^x(X_∞) = a_A(x) d`, so `a_A(x) = x/d`. -/
theorem source_wrightFisher_terminal_conditional_law (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) (x : Fin (N+1))
    (hpos : S.measure {ω | S.trajectory ω 0 = x} ≠ 0) :
    let A := {ω | S.trajectory ω 0 = x}
    let aA := (S.measure[{ω | ∃ n, S.trajectory ω n = Fin.last N} | A]).toReal
    let L := wrightFisherTerminal S
    (S.measure[|A]).map L =
      ENNReal.ofReal aA • Measure.dirac (N : ℝ) + ENNReal.ofReal (1 - aA) • Measure.dirac 0 ∧
    (∫ ω, ((S.trajectory ω 0).val : ℝ) ∂S.measure[|A]) = x.val ∧
    (∫ ω, L ω ∂S.measure[|A]) = x.val ∧
    (x.val : ℝ) = aA * N ∧
    aA = (x.val : ℝ) / N := by
  intro A aA L
  let := S.probability
  obtain ⟨-, -, hLm, -, -, h01, -, -, hx⟩ := source_wrightFisher_terminal S hK
  obtain ⟨hint1, hint2, -⟩ := hx x
  obtain ⟨-, -, hc⟩ := source_wrightFisher_absorption_probabilities S hK x
  obtain ⟨hcA, hcB⟩ := hc hpos
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have hA : MeasurableSet A :=
    (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton x)
  have haA : aA = (x.val : ℝ) / N := by
    change (S.measure[_ | A]).toReal = _
    rw [hcA, ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
  have hPA : S.measure.real A ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top _ _⟩
  have hcondint (g : Ω → ℝ) : (∫ ω, g ω ∂S.measure[|A]) =
      (S.measure.real A)⁻¹ * ∫ ω in A, g ω ∂S.measure := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      measureReal_def]
  have hX0 : (∫ ω, ((S.trajectory ω 0).val : ℝ) ∂S.measure[|A]) = x.val := by
    rw [hcondint, hint2]
    change (S.measure.real A)⁻¹ * ((x.val : ℝ) * S.measure.real A) = _
    field_simp
  have hL : (∫ ω, L ω ∂S.measure[|A]) = x.val := by
    rw [hcondint, hint1, hint2]
    change (S.measure.real A)⁻¹ * ((x.val : ℝ) * S.measure.real A) = _
    field_simp
  refine ⟨?_, hX0, hL, by rw [haA]; field_simp, haA⟩
  -- the conditional law of `L`
  have hcond_ac : S.measure[|A] ≪ S.measure := ProbabilityTheory.cond_absolutelyContinuous
  have hL01 : ∀ᵐ ω ∂S.measure[|A], L ω = 0 ∨ L ω = N := hcond_ac.ae_le h01
  have hLmeas : Measurable L := hLm.measurable
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := S.measure) hpos
  have hEN : (S.measure[|A]) {ω | L ω = N} = ENNReal.ofReal aA := by
    rw [haA, ← hcA]
    apply measure_congr
    filter_upwards [hcond_ac.ae_le ((source_wrightFisher_terminal S hK).2.2.2.2.2.2.1)] with ω h
    exact propext h
  have hE0 : (S.measure[|A]) {ω | L ω = 0} = ENNReal.ofReal (1 - aA) := by
    rw [haA, show (1 : ℝ) - (x.val : ℝ) / N = ((N : ℝ) - x.val) / N by field_simp, ← hcB]
    apply measure_congr
    filter_upwards [hcond_ac.ae_le ((source_wrightFisher_terminal S hK).2.2.2.2.2.2.2.1)] with ω h
    exact propext h
  classical
  ext B hB
  rw [Measure.map_apply hLmeas hB]
  have hsplit : L ⁻¹' B =ᵐ[S.measure[|A]]
      ((if (N : ℝ) ∈ B then {ω | L ω = N} else ∅) ∪ (if (0 : ℝ) ∈ B then {ω | L ω = 0} else ∅)) := by
    filter_upwards [hL01] with ω h
    apply propext
    rcases h with h | h <;> by_cases h1 : (N : ℝ) ∈ B <;> by_cases h2 : (0 : ℝ) ∈ B <;>
      simp [h, h1, h2, hN0, hN0.symm]
  rw [measure_congr hsplit]
  have hdisj : Disjoint {ω | L ω = N} {ω | L ω = 0} := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact hN0 ((show L ω = N from h1).symm.trans h2)
  have hmE : MeasurableSet {ω | L ω = N} := hLmeas (measurableSet_singleton _)
  have hm0 : MeasurableSet {ω | L ω = 0} := hLmeas (measurableSet_singleton _)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  by_cases h1 : (N : ℝ) ∈ B <;> by_cases h2 : (0 : ℝ) ∈ B <;>
    simp [h1, h2, hEN, hE0, measure_union hdisj hm0]

end ProSto.Markov
