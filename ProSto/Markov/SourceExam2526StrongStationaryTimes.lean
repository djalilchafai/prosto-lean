import ProSto.Markov.InvariantTransientDominatedLimit
import ProSto.Markov.KolmogorovSourceWeightCriterion
import ProSto.Markov.SourceWeakMarkovComplete
import ProSto.Markov.ConstructCmCanonicalMarginals
import ProSto.Markov.NaturalPositivePaths
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Independence.Basic

/-!
# Strong stationary times and convergence to equilibrium

Source: `examen-prosto-2025-2026.tex`, problem "Temps forts de stationnarité
et convergence à l'équilibre", lines 222–335 (definition and part 5) and the
solution of part 5, lines 647–686.

A Markov chain `CM(E,P)` is taken relative to a filtration `ℱ` (the exam uses
both the natural filtration and, for the hypercube, the filtration of the
drivers): `X` is adapted and for every `A ∈ ℱ_n`,
`P(A, X_n = y, X_{n+1} = z) = P(A, X_n = y) P(y,z)`. The natural filtration of a
course chain `SourceMarkovProcess` is an instance
(`source_exam2526_sourceMarkov_filteredMarkov`).

A strong stationary time (TFS) is a stopping time `T` for `ℱ`, finite a.s.
(so that `X_T` is a random variable), with `T` and `X_T` independent and
`X_T ∼ μ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

/-- `X` is a Markov chain with kernel `P` relative to the filtration `ℱ`. -/
structure Exam2526FilteredMarkov (ρ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → E) (P : E → E → ℝ≥0∞) : Prop where
  adapted : ∀ n y, MeasurableSet[ℱ n] {ω | X n ω = y}
  step : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A → ∀ y z,
    ρ (A ∩ {ω | X n ω = y} ∩ {ω | X (n + 1) ω = z}) = P y z * ρ (A ∩ {ω | X n ω = y})

/-- Source lines 227–230: a strong stationary time (TFS) for the chain `X` with
invariant law `μ`: a stopping time, a.s. finite so that `X_T` is defined, such
that `T` and `X_T` are independent and `X_T ∼ μ`. -/
structure Exam2526StrongStationaryTime (ρ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → E) (μ : E → ℝ≥0∞) (T : Ω → WithTop ℕ) : Prop where
  stopping : IsStoppingTime ℱ T
  finite : ∀ᵐ ω ∂ρ, T ω ≠ ⊤
  indep : IndepFun T (stoppedValue X T) ρ
  law : ∀ y, ρ (stoppedValue X T ⁻¹' {y}) = μ y

/-- The separation `s_x(n) = sup_y (1 - Pⁿ(x,y)/μ(y))`. -/
def exam2526Separation (P : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) (x : E) (n : ℕ) : ℝ :=
  ⨆ y, (1 - (countableKernelPower P n x y).toReal / (μ y).toReal)

/-- Total variation distance `½ ∑ |ν₁(x) - ν₂(x)|` between two laws on `E`. -/
def exam2526TV {α : Type*} (ν₁ ν₂ : α → ℝ) : ℝ :=
  (1 / 2) * ∑' x, |ν₁ x - ν₂ x|

section filtered

variable {ρ : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E} {P : E → E → ℝ≥0∞}

theorem Exam2526FilteredMarkov.measurableSet_eq (h : Exam2526FilteredMarkov ρ ℱ X P)
    (n : ℕ) (y : E) : MeasurableSet {ω | X n ω = y} :=
  ℱ.le n _ (h.adapted n y)

/-- Decomposition of an event according to the value of `X_j`. -/
theorem exam2526_measure_eq_tsum (h : Exam2526FilteredMarkov ρ ℱ X P) (j : ℕ)
    (S : Set Ω) (hS : MeasurableSet S) :
    ρ S = ∑' z, ρ (S ∩ {ω | X j ω = z}) := by
  have hU : S = ⋃ z, S ∩ {ω | X j ω = z} := by
    ext ω; simp
  conv_lhs => rw [hU]
  refine measure_iUnion ?_ (fun z => hS.inter (h.measurableSet_eq j z))
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro ω ha hb
  exact hab (ha.2.symm.trans hb.2)

/-- The `m`-step filtered Markov property. -/
theorem exam2526_filtered_multistep (h : Exam2526FilteredMarkov ρ ℱ X P) (k : ℕ)
    (A : Set Ω) (hA : MeasurableSet[ℱ k] A) (y : E) (m : ℕ) (x : E) :
    ρ (A ∩ {ω | X k ω = y} ∩ {ω | X (k + m) ω = x}) =
      countableKernelPower P m y x * ρ (A ∩ {ω | X k ω = y}) := by
  induction m generalizing x with
  | zero =>
    by_cases hyx : y = x
    · subst hyx
      have : A ∩ {ω | X k ω = y} ∩ {ω | X (k + 0) ω = y} = A ∩ {ω | X k ω = y} := by
        ext ω; simp only [add_zero, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [this]; simp [countableKernelPower]
    · have : A ∩ {ω | X k ω = y} ∩ {ω | X (k + 0) ω = x} = ∅ := by
        ext ω
        simp only [add_zero, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro ⟨_, h1⟩ h2; exact hyx (h1.symm.trans h2)
      rw [this]; simp [countableKernelPower, hyx]
  | succ m ih =>
    have hAy : MeasurableSet[ℱ (k + m)] (A ∩ {ω | X k ω = y}) :=
      ℱ.mono (Nat.le_add_right k m) _ (hA.inter (h.adapted k y))
    have hmeasS : MeasurableSet (A ∩ {ω | X k ω = y} ∩ {ω | X (k + (m + 1)) ω = x}) :=
      (ℱ.le _ _ hAy).inter (h.measurableSet_eq _ x)
    rw [exam2526_measure_eq_tsum h (k + m) _ hmeasS]
    have hterm : ∀ z, ρ (A ∩ {ω | X k ω = y} ∩ {ω | X (k + (m + 1)) ω = x} ∩
        {ω | X (k + m) ω = z}) =
        P z x * (countableKernelPower P m y z * ρ (A ∩ {ω | X k ω = y})) := by
      intro z
      have hs := h.step (k + m) _ hAy z x
      have hset : A ∩ {ω | X k ω = y} ∩ {ω | X (k + (m + 1)) ω = x} ∩
          {ω | X (k + m) ω = z} =
          A ∩ {ω | X k ω = y} ∩ {ω | X (k + m) ω = z} ∩ {ω | X (k + m + 1) ω = x} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← add_assoc]; tauto
      rw [hset, hs, ih z]
    simp_rw [hterm]
    change _ = (∑' z, countableKernelPower P m y z * P z x) * _
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr (fun z => by ring)

/-- One-time marginal for an initial point mass. -/
theorem exam2526_filtered_marginal_of_initial (h : Exam2526FilteredMarkov ρ ℱ X P)
    [IsProbabilityMeasure ρ] (x : E) (h0 : ρ {ω | X 0 ω = x} = 1) (n : ℕ) (y : E) :
    ρ {ω | X n ω = y} = countableKernelPower P n x y := by
  have hm := exam2526_filtered_multistep h 0 Set.univ MeasurableSet.univ x n y
  simp only [Set.univ_inter, zero_add, h0, mul_one] at hm
  rw [← hm]
  refine (measure_congr ?_).symm
  have hae : ∀ᵐ ω ∂ρ, X 0 ω = x := by
    rw [ae_iff]
    have hc : {a | ¬X 0 a = x} = {ω | X 0 ω = x}ᶜ := rfl
    rw [hc, measure_compl (h.measurableSet_eq 0 x) (measure_ne_top _ _), h0, measure_univ,
      tsub_self]
  filter_upwards [hae] with ω hω
  change (X 0 ω = x ∧ X n ω = y) ↔ (X n ω = y)
  simp [hω]

end filtered

section tfs

variable {ρ : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E} {P : E → E → ℝ≥0∞}
  {μ : E → ℝ≥0∞} {T : Ω → WithTop ℕ}

/-- `P(T = k, X_k = y) = P(T = k) μ(y)` for a TFS. -/
theorem exam2526_tfs_slice (hT : Exam2526StrongStationaryTime ρ ℱ X μ T) (k : ℕ) (y : E) :
    ρ ({ω | T ω = k} ∩ {ω | X k ω = y}) = ρ {ω | T ω = k} * μ y := by
  have hset : {ω | T ω = k} ∩ {ω | X k ω = y} = T ⁻¹' {(k : WithTop ℕ)} ∩ stoppedValue X T ⁻¹' {y} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      stoppedValue]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; exact h2⟩
  rw [hset, hT.indep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), hT.law y]
  rfl

/-- Question 5(a) (lines 314–316) and its solution (lines 649–659): for a TFS,
`P(T ≤ n, X_n = x) = P(T ≤ n) μ(x)`. -/
theorem source_exam2526_tfs_partial_stationarity (hX : Exam2526FilteredMarkov ρ ℱ X P)
    (hμ : InvariantENNWeight P μ) (hT : Exam2526StrongStationaryTime ρ ℱ X μ T)
    (n : ℕ) (x : E) :
    ρ ({ω | T ω ≤ n} ∩ {ω | X n ω = x}) = ρ {ω | T ω ≤ n} * μ x := by
  have hTk : ∀ k : ℕ, MeasurableSet[ℱ k] {ω | T ω = k} := fun k =>
    hT.stopping.measurableSet_eq k
  -- each slice k ≤ n
  have hslice : ∀ k ∈ Finset.range (n + 1),
      ρ ({ω | T ω = k} ∩ {ω | X n ω = x}) = ρ {ω | T ω = k} * μ x := by
    intro k hk
    have hkn : k + (n - k) = n := by
      have := Finset.mem_range.mp hk; omega
    have hmeas : MeasurableSet ({ω | T ω = k} ∩ {ω | X n ω = x}) :=
      (ℱ.le k _ (hTk k)).inter (hX.measurableSet_eq n x)
    rw [exam2526_measure_eq_tsum hX k _ hmeas]
    have hterm : ∀ y, ρ ({ω | T ω = k} ∩ {ω | X n ω = x} ∩ {ω | X k ω = y}) =
        ρ {ω | T ω = k} * (countableKernelPower P (n - k) y x * μ y) := by
      intro y
      have hm := exam2526_filtered_multistep hX k _ (hTk k) y (n - k) x
      rw [hkn, exam2526_tfs_slice hT k y] at hm
      have hset : {ω | T ω = k} ∩ {ω | X n ω = x} ∩ {ω | X k ω = y} =
          {ω | T ω = k} ∩ {ω | X k ω = y} ∩ {ω | X n ω = x} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hset, hm]; ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, invariantENNWeight_kernelPower P μ hμ (n - k) x]
  have hle : {ω | T ω ≤ (n : WithTop ℕ)} = ⋃ k ∈ Finset.range (n + 1), {ω | T ω = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      cases hω : T ω with
      | top => rw [hω] at h; exact absurd h (by simp)
      | coe t =>
        rw [hω] at h
        have h' : t ≤ n := ENat.natCast_le_natCast.mp h
        exact ⟨t, by omega, rfl⟩
    · rintro ⟨k, hk, hω⟩; rw [hω]; exact ENat.natCast_le_natCast.mpr (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k : ℕ => {ω | T ω = (k : WithTop ℕ)}) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    exact hab (Nat.cast_injective (ha.symm.trans hb))
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k : ℕ => {ω | T ω = (k : WithTop ℕ)} ∩ {ω | X n ω = x}) := by
    intro a ha b hb hab
    exact (hdisj ha hb hab).mono Set.inter_subset_left Set.inter_subset_left
  have hU : {ω | T ω ≤ (n : WithTop ℕ)} ∩ {ω | X n ω = x} =
      ⋃ k ∈ Finset.range (n + 1), ({ω | T ω = k} ∩ {ω | X n ω = x}) := by
    rw [hle, Set.iUnion₂_inter]
  rw [hU, measure_biUnion_finset hdisj' (fun k _ =>
      (ℱ.le k _ (hTk k)).inter (hX.measurableSet_eq n x)),
    hle, measure_biUnion_finset hdisj (fun k _ => ℱ.le k _ (hTk k)), Finset.sum_mul]
  exact Finset.sum_congr rfl hslice

/-- An irreducible invariant law charges every state. -/
theorem exam2526_invariant_pos (hirr : SourceCycleIrreducible P) (hμ : InvariantENNWeight P μ)
    (hμsum : ∑' y, μ y = 1) (y : E) : 0 < μ y := by
  refine invariantENNWeight_pos_of_irreducible P μ hμ ?_ hirr.2 y
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have : ∑' y, μ y = 0 := tsum_eq_zero_iff.mpr (fun z => le_antisymm (hne z) bot_le)
  rw [hμsum] at this; exact one_ne_zero this

/-- Question 5(b) (lines 317–322) and its solution (lines 660–671): if `T` is a TFS
for `X₀ = x` a.s., then `s_x(n) ≤ P(T > n)`. -/
theorem source_exam2526_tfs_separation_le (hX : Exam2526FilteredMarkov ρ ℱ X P)
    [IsProbabilityMeasure ρ] (hirr : SourceCycleIrreducible P)
    (hμ : InvariantENNWeight P μ) (hμsum : ∑' y, μ y = 1)
    (x : E) (h0 : ρ {ω | X 0 ω = x} = 1) (hT : Exam2526StrongStationaryTime ρ ℱ X μ T)
    (n : ℕ) :
    exam2526Separation P μ x n ≤ (ρ {ω | (n : WithTop ℕ) < T ω}).toReal := by
  have hμtop : ∀ y, μ y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hμsum ▸ ENNReal.le_tsum y)
  have : Nonempty E := ⟨x⟩
  unfold exam2526Separation
  refine ciSup_le (fun y => ?_)
  have hpos := exam2526_invariant_pos hirr hμ hμsum y
  have hμr : 0 < (μ y).toReal := ENNReal.toReal_pos hpos.ne' (hμtop y)
  -- P^n(x,y) ≥ P(T ≤ n, X_n = y) = P(T ≤ n) μ(y)
  have hmarg := exam2526_filtered_marginal_of_initial hX x h0 n y
  have hge : ρ {ω | T ω ≤ n} * μ y ≤ countableKernelPower P n x y := by
    rw [← source_exam2526_tfs_partial_stationarity hX hμ hT n y, ← hmarg]
    exact measure_mono Set.inter_subset_right
  have hTle : MeasurableSet {ω | T ω ≤ (n : WithTop ℕ)} := ℱ.le n _ (hT.stopping n)
  have hcompl : ρ {ω | (n : WithTop ℕ) < T ω} = 1 - ρ {ω | T ω ≤ n} := by
    have : {ω | (n : WithTop ℕ) < T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
      ext ω; simp
    rw [this, measure_compl hTle (measure_ne_top _ _), measure_univ]
  have hge' : (ρ {ω | T ω ≤ n}).toReal * (μ y).toReal ≤ (countableKernelPower P n x y).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by rw [← hmarg]; exact measure_ne_top _ _) hge
  rw [hcompl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have : (ρ {ω | T ω ≤ n}).toReal ≤ (countableKernelPower P n x y).toReal / (μ y).toReal := by
    rw [le_div_iff₀ hμr]; exact hge'
  linarith

/-- Question 5(c) (lines 323–325) and its solution (lines 672–679): for two laws,
`½ ∑ₓ |ν₁(x) - ν₂(x)| = ∑_{y : ν₁(y) < ν₂(y)} (ν₂(y) - ν₁(y))`. -/
theorem source_exam2526_tv_eq_sum {α : Type*} (ν₁ ν₂ : α → ℝ) (h₁ : ∀ x, 0 ≤ ν₁ x)
    (h₂ : ∀ x, 0 ≤ ν₂ x) (hs₁ : HasSum ν₁ 1) (hs₂ : HasSum ν₂ 1) :
    exam2526TV ν₁ ν₂ = ∑' y : {y // ν₁ y < ν₂ y}, (ν₂ y - ν₁ y) := by
  have hpos : ∀ x, max (ν₂ x - ν₁ x) 0 = {y | ν₁ y < ν₂ y}.indicator (fun y => ν₂ y - ν₁ y) x := by
    intro x
    by_cases hx : ν₁ x < ν₂ x
    · simp [Set.indicator, hx, le_of_lt (sub_pos.mpr hx)]
    · simp [Set.indicator, hx, sub_nonpos.mpr (not_lt.mp hx)]
  have hsd : HasSum (fun x => ν₁ x - ν₂ x) 0 := by simpa using hs₁.sub hs₂
  have hsumpos : Summable (fun x => max (ν₂ x - ν₁ x) 0) := by
    refine Summable.of_nonneg_of_le (fun x => le_max_right _ _) (fun x => ?_) hs₂.summable
    exact max_le (by linarith [h₁ x]) (h₂ x)
  have habs : ∀ x, |ν₁ x - ν₂ x| = (ν₁ x - ν₂ x) + 2 * max (ν₂ x - ν₁ x) 0 := by
    intro x
    rcases le_total (ν₁ x) (ν₂ x) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have hsabs : HasSum (fun x => |ν₁ x - ν₂ x|) (0 + 2 * ∑' x, max (ν₂ x - ν₁ x) 0) := by
    simp_rw [habs]
    exact hsd.add (hsumpos.hasSum.mul_left 2)
  unfold exam2526TV
  rw [hsabs.tsum_eq, zero_add, ← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero), one_mul]
  simp_rw [hpos]
  exact (tsum_subtype {y | ν₁ y < ν₂ y} (fun y => ν₂ y - ν₁ y)).symm

/-- Solution of question 5(d), display of lines 681–686, with
`A_{x,n} = {y : Pⁿ(x,y) < μ(y)}`:
`d_VT(Pⁿ(x,·),μ) = ∑_{A} (μ(y) - Pⁿ(x,y)) = ∑_{A} μ(y)(1 - Pⁿ(x,y)/μ(y)) ≤ s_x(n)`. -/
theorem source_exam2526_tv_separation_steps (hrow : ∀ z, ∑' y, P z y = 1)
    (hμsum : ∑' y, μ y = 1) (x : E) (n : ℕ) :
    let p : E → ℝ := fun y => (countableKernelPower P n x y).toReal
    let q : E → ℝ := fun y => (μ y).toReal
    exam2526TV p q = ∑' y : {y // p y < q y}, (q y - p y) ∧
      ∑' y : {y // p y < q y}, (q y - p y) = ∑' y : {y // p y < q y}, q y * (1 - p y / q y) ∧
      ∑' y : {y // p y < q y}, q y * (1 - p y / q y) ≤ exam2526Separation P μ x n := by
  intro p q
  have hptop : ∀ y, countableKernelPower P n x y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (countableKernelPower_le_one P hrow n x y)
  have hμtop : ∀ y, μ y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hμsum ▸ ENNReal.le_tsum y)
  have hps : HasSum p 1 := by
    have h1 := ENNReal.hasSum_toReal (f := fun y => countableKernelPower P n x y)
      (by rw [countableKernelPower_row_sum P hrow n x]; simp)
    rw [← ENNReal.tsum_toReal_eq hptop, countableKernelPower_row_sum P hrow n x,
      ENNReal.toReal_one] at h1
    exact h1
  have hqs : HasSum q 1 := by
    have h1 := ENNReal.hasSum_toReal (f := μ) (by rw [hμsum]; simp)
    rw [← ENNReal.tsum_toReal_eq hμtop, hμsum, ENNReal.toReal_one] at h1
    exact h1
  have hp0 : ∀ y, 0 ≤ p y := fun y => ENNReal.toReal_nonneg
  have hq0 : ∀ y, 0 ≤ q y := fun y => ENNReal.toReal_nonneg
  set s := exam2526Separation P μ x n with hs
  have hbdd : BddAbove (Set.range fun y => 1 - p y / q y) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; have := div_nonneg (hp0 y) (hq0 y); linarith⟩
  have hle_s : ∀ y, 1 - p y / q y ≤ s := fun y => le_ciSup hbdd y
  -- s ≥ 0: some y has p y ≤ q y
  have hs0 : 0 ≤ s := by
    by_contra hneg
    simp only [not_le] at hneg
    have hlt : ∀ y, q y < p y := by
      intro y
      have h1 := hle_s y
      by_cases hqy : q y = 0
      · rw [hqy, div_zero] at h1; linarith
      · have hqpos : 0 < q y := lt_of_le_of_ne (hq0 y) (Ne.symm hqy)
        have : 1 < p y / q y := by linarith
        rwa [one_lt_div hqpos] at this
    have hne : Nonempty E := ⟨x⟩
    obtain ⟨y⟩ := hne
    have := hasSum_lt (fun z => (hlt z).le) (hlt y) hqs hps
    exact lt_irrefl _ this
  refine ⟨source_exam2526_tv_eq_sum p q hp0 hq0 hps hqs, ?_, ?_⟩
  · refine tsum_congr (fun y => ?_)
    have hqy : 0 < q y := lt_of_le_of_lt (hp0 y) y.2
    field_simp
  have hsubsum : Summable (fun y : {y // p y < q y} => q y - p y) := by
    refine Summable.of_nonneg_of_le (fun y => sub_nonneg.mpr y.2.le) (fun y => ?_)
      (hqs.summable.subtype _)
    show q y - p y ≤ q y
    linarith [hp0 y]
  calc ∑' y : {y // p y < q y}, q y * (1 - p y / q y)
      ≤ ∑' y : {y // p y < q y}, q y * s := by
        refine Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hle_s y) (hq0 y)) ?_ ?_
        · refine hsubsum.congr (fun y => ?_)
          have hqy : 0 < q y := lt_of_le_of_lt (hp0 y) y.2
          field_simp
        · exact (hqs.summable.subtype _).mul_right s
    _ = (∑' y : {y // p y < q y}, q y) * s := by rw [tsum_mul_right]
    _ ≤ 1 * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs0
        rw [← hqs.tsum_eq]
        exact Summable.tsum_subtype_le q {y | p y < q y} hq0 hqs.summable
    _ = s := one_mul s

/-- Question 5(d) (lines 326–328) and its solution (lines 680–686):
`d_VT(Pⁿ(x,·), μ) ≤ s_x(n)`. -/
theorem source_exam2526_tv_le_separation (hrow : ∀ z, ∑' y, P z y = 1)
    (hμsum : ∑' y, μ y = 1) (x : E) (n : ℕ) :
    exam2526TV (fun y => (countableKernelPower P n x y).toReal) (fun y => (μ y).toReal) ≤
      exam2526Separation P μ x n := by
  obtain ⟨h1, h2, h3⟩ := source_exam2526_tv_separation_steps hrow hμsum x n
  exact (h1.trans h2).le.trans h3

/-- Solution of question 5(b), displays of lines 661–671: for every `y`,
`Pⁿ(x,y) = P_x(X_n=y)`, `1 - P_x(X_n=y)/μ(y) ≤ 1 - P_x(X_n=y,T≤n)/μ(y)`,
`P_x(X_n=y,T≤n) = μ(y) P(T≤n)` and `1 - μ(y)P(T≤n)/μ(y) = P_x(T>n)`. -/
theorem source_exam2526_tfs_separation_steps (hX : Exam2526FilteredMarkov ρ ℱ X P)
    [IsProbabilityMeasure ρ] (hirr : SourceCycleIrreducible P)
    (hμ : InvariantENNWeight P μ) (hμsum : ∑' y, μ y = 1)
    (x : E) (h0 : ρ {ω | X 0 ω = x} = 1) (hT : Exam2526StrongStationaryTime ρ ℱ X μ T)
    (n : ℕ) (y : E) :
    (countableKernelPower P n x y).toReal = (ρ {ω | X n ω = y}).toReal ∧
      1 - (ρ {ω | X n ω = y}).toReal / (μ y).toReal ≤
        1 - (ρ ({ω | X n ω = y} ∩ {ω | T ω ≤ n})).toReal / (μ y).toReal ∧
      ρ ({ω | X n ω = y} ∩ {ω | T ω ≤ n}) = μ y * ρ {ω | T ω ≤ n} ∧
      1 - (μ y * ρ {ω | T ω ≤ n}).toReal / (μ y).toReal = (ρ {ω | (n : WithTop ℕ) < T ω}).toReal := by
  have hμtop : μ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hμsum ▸ ENNReal.le_tsum y)
  have hpos := exam2526_invariant_pos hirr hμ hμsum y
  have hμr : 0 < (μ y).toReal := ENNReal.toReal_pos hpos.ne' hμtop
  have hmarg := exam2526_filtered_marginal_of_initial hX x h0 n y
  have hTle : MeasurableSet {ω | T ω ≤ (n : WithTop ℕ)} := ℱ.le n _ (hT.stopping n)
  have hcompl : ρ {ω | (n : WithTop ℕ) < T ω} = 1 - ρ {ω | T ω ≤ n} := by
    have : {ω | (n : WithTop ℕ) < T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
      ext ω; simp
    rw [this, measure_compl hTle (measure_ne_top _ _), measure_univ]
  refine ⟨by rw [hmarg], ?_, ?_, ?_⟩
  · have hle : (ρ ({ω | X n ω = y} ∩ {ω | T ω ≤ n})).toReal ≤ (ρ {ω | X n ω = y}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have := div_le_div_of_nonneg_right hle hμr.le
    linarith
  · rw [Set.inter_comm, source_exam2526_tfs_partial_stationarity hX hμ hT n y, mul_comm]
  · rw [ENNReal.toReal_mul, mul_div_cancel_left₀ _ hμr.ne',
      hcompl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Solution of question 5(c), lines 672–679, with `A = {y : ν₁(y) < ν₂(y)}`:
`(ν₁ - ν₂)(A) = (ν₂ - ν₁)(Aᶜ)` and
`d_VT(ν₁,ν₂) = ½ ∑_{A} (ν₂ - ν₁) + ½ ∑_{Aᶜ} (ν₁ - ν₂) = 2 · ½ ∑_{A} (ν₂ - ν₁)`. -/
theorem source_exam2526_tv_steps {α : Type*} (ν₁ ν₂ : α → ℝ) (h₁ : ∀ x, 0 ≤ ν₁ x)
    (h₂ : ∀ x, 0 ≤ ν₂ x) (hs₁ : HasSum ν₁ 1) (hs₂ : HasSum ν₂ 1) :
    let A : Set α := {y | ν₁ y < ν₂ y}
    ∑' y : A, (ν₁ y - ν₂ y) = ∑' y : ↥Aᶜ, (ν₂ y - ν₁ y) ∧
      exam2526TV ν₁ ν₂ = 1 / 2 * ∑' y : A, (ν₂ y - ν₁ y) + 1 / 2 * ∑' y : ↥Aᶜ, (ν₁ y - ν₂ y) ∧
      exam2526TV ν₁ ν₂ = 2 * (1 / 2) * ∑' y : A, (ν₂ y - ν₁ y) := by
  intro A
  have hmem : ∀ y, y ∈ A ↔ ν₁ y < ν₂ y := fun y => Iff.rfl
  clear_value A
  have hd : Summable (fun x => ν₁ x - ν₂ x) := hs₁.summable.sub hs₂.summable
  have hd' : Summable (fun x => ν₂ x - ν₁ x) := hs₂.summable.sub hs₁.summable
  have hz : ∑' x, (ν₁ x - ν₂ x) = 0 := by rw [(hs₁.sub hs₂).tsum_eq]; ring
  have hsplit := (hd.subtype (· ∈ A)).tsum_add_tsum_compl (hd.subtype (· ∈ Aᶜ))
  have hneg : ∀ B : Set α, ∑' y : B, (ν₂ y - ν₁ y) = -∑' y : B, (ν₁ y - ν₂ y) := by
    intro B; rw [← tsum_neg]; exact tsum_congr (fun y => by ring)
  have h1 : ∑' y : A, (ν₁ y - ν₂ y) = ∑' y : ↥Aᶜ, (ν₂ y - ν₁ y) := by
    rw [hneg]; try simp only [Function.comp_def] at hsplit
    linarith
  have habs : Summable (fun x => |ν₁ x - ν₂ x|) := hd.abs
  have hsplit2 := (habs.subtype (· ∈ A)).tsum_add_tsum_compl (habs.subtype (· ∈ Aᶜ))
  try simp only [Function.comp_def] at hsplit2
  have hA : ∑' y : A, |ν₁ y - ν₂ y| = ∑' y : A, (ν₂ y - ν₁ y) :=
    tsum_congr (fun y => by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ((hmem y).1 y.2))])
  have hAc : ∑' y : ↥Aᶜ, |ν₁ y - ν₂ y| = ∑' y : ↥Aᶜ, (ν₁ y - ν₂ y) :=
    tsum_congr (fun y => by
      have : ¬ ν₁ y < ν₂ y := fun h => y.2 ((hmem y).2 h)
      rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp this))])
  have h2 : exam2526TV ν₁ ν₂ = 1 / 2 * ∑' y : A, (ν₂ y - ν₁ y) +
      1 / 2 * ∑' y : ↥Aᶜ, (ν₁ y - ν₂ y) := by
    unfold exam2526TV; rw [← hsplit2, hA, hAc]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  have : ∑' y : ↥Aᶜ, (ν₁ y - ν₂ y) = ∑' y : A, (ν₂ y - ν₁ y) := by
    rw [hneg A]; try simp only [Function.comp_def] at hsplit
    linarith
  rw [this]; ring

/-- Lines 330–333: if `T` is a TFS for `X₀ = x` a.s., then
`d_VT(Pⁿ(x,·), μ) ≤ P(T > n)`. -/
theorem source_exam2526_tv_le_tail (hX : Exam2526FilteredMarkov ρ ℱ X P)
    [IsProbabilityMeasure ρ] (hrow : ∀ z, ∑' y, P z y = 1) (hirr : SourceCycleIrreducible P)
    (hμ : InvariantENNWeight P μ) (hμsum : ∑' y, μ y = 1)
    (x : E) (h0 : ρ {ω | X 0 ω = x} = 1) (hT : Exam2526StrongStationaryTime ρ ℱ X μ T)
    (n : ℕ) :
    exam2526TV (fun y => (countableKernelPower P n x y).toReal) (fun y => (μ y).toReal) ≤
      (ρ {ω | (n : WithTop ℕ) < T ω}).toReal :=
  (source_exam2526_tv_le_separation hrow hμsum x n).trans
    (source_exam2526_tfs_separation_le hX hirr hμ hμsum x h0 hT n)

end tfs

section natural

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The natural filtration of a course chain `CM(E,P)` makes it a filtered
Markov chain in the above sense, so all statements above apply to stopping
times of the natural filtration. -/
theorem source_exam2526_sourceMarkov_filteredMarkov (S : SourceMarkovProcess Ω' E) :
    Exam2526FilteredMarkov S.measure (sourceMarkovProcessFiltration S)
      (fun n ω => S.trajectory ω n) S.transition := by
  have := S.probability
  refine ⟨?_, ?_⟩
  · intro n y
    change MeasurableSet[MeasurableSpace.comap (generalPathPrefix S.trajectory n)
      MeasurableSpace.pi] _
    refine ⟨{p | p (Fin.last n) = y}, (measurableSet_singleton y).preimage
      (measurable_pi_apply _), ?_⟩
    ext ω; simp [generalPathPrefix]
  · intro n A hA y z
    by_cases hpos : S.measure {ω | S.trajectory ω n = y} = 0
    · have h1 : S.measure (A ∩ {ω | S.trajectory ω n = y}) = 0 :=
        measure_mono_null Set.inter_subset_right hpos
      have h2 : S.measure (A ∩ {ω | S.trajectory ω n = y} ∩ {ω | S.trajectory ω (n + 1) = z}) = 0 :=
        measure_mono_null Set.inter_subset_left h1
      simp [h1, h2]
    · have hw := (sourceMarkov_weakMarkov S n y hpos).2.2.2.2.1 A hA {ω | ω 1 = z}
        ((measurableSet_singleton z).preimage (measurable_pi_apply 1))
      rw [canonicalSourceLawFrom_marginal, countableKernelPower_one] at hw
      have hYm : MeasurableSet {ω | S.trajectory ω n = y} :=
        (measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S n)
      have hAm : MeasurableSet A := (sourceMarkovProcessFiltration S).le n _ hA
      unfold sourceMarkovStateConditionedMeasure at hw
      simp only [smul_apply, smul_eq_mul] at hw
      rw [Measure.restrict_apply (by
          exact ((measurableSet_singleton z).preimage
            (sourceMarkovProcess_coordinate_measurable S (n + 1))).inter hAm),
        Measure.restrict_apply hAm] at hw
      have hne : (S.measure {ω | S.trajectory ω n = y})⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
      have hne' : (S.measure {ω | S.trajectory ω n = y})⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos
      rw [mul_left_comm] at hw
      have hw' := (ENNReal.mul_right_inj hne hne').mp hw
      have hset : sourceMarkovTimeShift S n ⁻¹' {ω | ω 1 = z} ∩ A ∩ {ω | S.trajectory ω n = y} =
          A ∩ {ω | S.trajectory ω n = y} ∩ {ω | S.trajectory ω (n + 1) = z} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          sourceMarkovTimeShift]; tauto
      rw [hset] at hw'
      exact hw'

end natural

end ProSto.Markov
