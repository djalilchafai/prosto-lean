import ProSto.Markov.SourceFiniteStateCoordinates
import ProSto.Markov.FiniteSourceClassInvariantLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite state spaces: the unique invariant law of each recurrence class,
and the convexity–compactness (Cesàro) existence argument for invariant laws,
including the failure of compactness of the set of laws on an infinite space.
Source: `ch-markov.tex`, lines 3518–3519 and 3548–3572. -/
open MeasureTheory Set Matrix Filter
open scoped Matrix ENNReal Topology
set_option linter.deprecated false
noncomputable section
namespace ProSto.Markov

section ClassLaw
variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Source lines 3518–3519: on a finite state space, the recurrence class of a
recurrent state `x` carries a unique invariant law (an invariant weight of total
mass one vanishing outside the class). -/
theorem source_finite_recurrent_class_unique_invariant_law_k3
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hx : sourceStateRecurrent K hK x) :
    ∃! μ : E → ℝ≥0∞, InvariantENNWeight K μ ∧ (∑' y, μ y) = 1 ∧
      ∀ y, y ∉ sourceCommunicationClass K x → μ y = 0 := by
  refine ⟨sourceRecurrentClassProbability K hK x hx,
    sourceRecurrentClassProbability_properties K hK x hx, ?_⟩
  rintro μ ⟨hinv, hsum, hs⟩
  exact sourceRecurrentClassProbability_unique K hK x hx μ hinv hsum hs

end ClassLaw

section Simplex
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Source lines 3551–3553: the simplex `Λ_E` (Mathlib's `stdSimplex`) is the set
of row vectors with nonnegative coordinates summing to one; these are exactly the
vectors of singleton masses of the probability measures (laws) on `E`. -/
theorem source_finite_law_simplex_k3 [MeasurableSpace E] [MeasurableSingletonClass E]
    (p : E → ℝ) :
    (p ∈ stdSimplex ℝ E ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) ∧
    (p ∈ stdSimplex ℝ E ↔ ∃ μ : Measure E, IsProbabilityMeasure μ ∧ ∀ x, μ.real {x} = p x) := by
  refine ⟨Iff.rfl, ⟨?_, ?_⟩⟩
  · intro hp
    let μ := sourceReversibleWeightMeasure (fun x => ENNReal.ofReal (p x))
    refine ⟨μ, ⟨?_⟩, fun x => ?_⟩
    · change (Measure.sum _) univ = 1
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x), hp.2, ENNReal.ofReal_one]
    · rw [Measure.real, sourceReversibleWeightMeasure_singleton, ENNReal.toReal_ofReal (hp.1 x)]
  · rintro ⟨μ, hμ, hm⟩
    refine ⟨fun x => (hm x) ▸ measureReal_nonneg, ?_⟩
    simp only [← hm, sum_measureReal_singleton, Finset.coe_univ]
    simp [Measure.real]

/-- The Cesàro average `ν_n = (μ₀ + μ₀P + ⋯ + μ₀P^{n-1})/n` (source line 3556). -/
def sourceCesaroLawK3 (P : Matrix E E ℝ) (p : E → ℝ) (n : ℕ) : E → ℝ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, p ᵥ* P ^ k

/-- The laws `μ₀Pᵏ` stay in the simplex. -/
theorem source_law_power_mem_simplex_k3 (P : Matrix E E ℝ) (hP : P ∈ rowStochastic ℝ E)
    (p : E → ℝ) (hp : p ∈ stdSimplex ℝ E) (k : ℕ) : p ᵥ* P ^ k ∈ stdSimplex ℝ E := by
  have h := (rowStochastic ℝ E).pow_mem hP k
  refine ⟨nonneg_vecMul_of_mem_rowStochastic h hp.1, ?_⟩
  simpa [dotProduct] using vecMul_dotProduct_one_eq_one_rowStochastic h
    (show p ⬝ᵥ 1 = 1 by simpa [dotProduct] using hp.2)

/-- Source lines 3553–3558: `Λ_E` is convex, and for `μ₀ ∈ Λ_E` and every `n ≥ 1`
the Cesàro average `ν_n` lies in `Λ_E`. -/
theorem source_cesaro_average_mem_simplex_k3 (P : Matrix E E ℝ) (hP : P ∈ rowStochastic ℝ E)
    (p : E → ℝ) (hp : p ∈ stdSimplex ℝ E) :
    Convex ℝ (stdSimplex ℝ E) ∧ ∀ n : ℕ, 1 ≤ n → sourceCesaroLawK3 P p n ∈ stdSimplex ℝ E := by
  refine ⟨convex_stdSimplex ℝ E, fun n hn => ?_⟩
  have := (convex_stdSimplex ℝ E).centerMass_mem (t := Finset.range n)
    (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (by simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n))
    (fun k _ => source_law_power_mem_simplex_k3 P hP p hp k)
  simpa [sourceCesaroLawK3, Finset.centerMass] using this

/-- Source display (3562–3568): `ν_n P = (μ₀P + ⋯ + μ₀Pⁿ)/n = ν_n − (μ₀ − μ₀Pⁿ)/n`. -/
theorem source_cesaro_average_shift_identity_k3 (P : Matrix E E ℝ) (p : E → ℝ) (n : ℕ) :
    sourceCesaroLawK3 P p n ᵥ* P = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, p ᵥ* P ^ (k + 1) ∧
    sourceCesaroLawK3 P p n ᵥ* P =
      sourceCesaroLawK3 P p n - (n : ℝ)⁻¹ • (p - p ᵥ* P ^ n) := by
  have h1 : sourceCesaroLawK3 P p n ᵥ* P = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, p ᵥ* P ^ (k + 1) := by
    unfold sourceCesaroLawK3
    rw [Matrix.smul_vecMul, Matrix.sum_vecMul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.vecMul_vecMul, pow_succ]
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold sourceCesaroLawK3
  have hs : ∑ k ∈ Finset.range n, p ᵥ* P ^ (k + 1) =
      ∑ k ∈ Finset.range n, p ᵥ* P ^ k - (p - p ᵥ* P ^ n) := by
    have := Finset.sum_range_succ' (fun k => p ᵥ* P ^ k) n
    rw [Finset.sum_range_succ] at this
    simp only [pow_zero, Matrix.vecMul_one] at this
    rw [sub_sub_eq_add_sub, eq_sub_iff_add_eq, ← this]
  rw [hs, smul_sub]

/-- `ν_n P − ν_n → 0`. -/
theorem source_cesaro_defect_tendsto_zero_k3 (P : Matrix E E ℝ) (hP : P ∈ rowStochastic ℝ E)
    (p : E → ℝ) (hp : p ∈ stdSimplex ℝ E) :
    Tendsto (fun n => sourceCesaroLawK3 P p n ᵥ* P - sourceCesaroLawK3 P p n) atTop (𝓝 0) := by
  have heq (n : ℕ) : sourceCesaroLawK3 P p n ᵥ* P - sourceCesaroLawK3 P p n =
      -((n : ℝ)⁻¹ • (p - p ᵥ* P ^ n)) := by
    rw [(source_cesaro_average_shift_identity_k3 P p n).2]; abel
  simp_rw [heq]
  rw [show (0 : E → ℝ) = -0 by simp]
  refine Tendsto.neg ?_
  have hb (n : ℕ) : ‖p - p ᵥ* P ^ n‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    have h1 := source_law_power_mem_simplex_k3 P hP p hp n
    have a1 : p x ≤ 1 := by
      rw [← hp.2]; exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
    have a2 : (p ᵥ* P ^ n) x ≤ 1 := by
      rw [← h1.2]; exact Finset.single_le_sum (fun y _ => h1.1 y) (Finset.mem_univ x)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1 x, h1.1 x]
  refine squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹) (fun n => ?_) tendsto_inv_atTop_nhds_zero_nat
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (hb n) (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)

/-- Source lines 3569–3570: every cluster value of `(ν_n)_{n ≥ 1}` is an invariant law. -/
theorem source_cesaro_cluster_point_invariant_k3 (P : Matrix E E ℝ) (hP : P ∈ rowStochastic ℝ E)
    (p : E → ℝ) (hp : p ∈ stdSimplex ℝ E) (q : E → ℝ)
    (hq : MapClusterPt q atTop (fun n => sourceCesaroLawK3 P p (n + 1))) :
    q ∈ stdSimplex ℝ E ∧ q ᵥ* P = q := by
  obtain ⟨ψ, hψ, hl⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hq
  have hmem : q ∈ stdSimplex ℝ E :=
    (isCompact_stdSimplex ℝ E).isClosed.mem_of_tendsto hl (Eventually.of_forall fun n =>
      (source_cesaro_average_mem_simplex_k3 P hP p hp).2 _ (by omega))
  refine ⟨hmem, ?_⟩
  have hc : Continuous fun v : E → ℝ => v ᵥ* P - v :=
    (continuous_id.matrix_vecMul continuous_const).sub continuous_id
  have h1 := (hc.tendsto q).comp hl
  have h2 : Tendsto (fun n => sourceCesaroLawK3 P p (ψ n + 1) ᵥ* P - sourceCesaroLawK3 P p (ψ n + 1))
      atTop (𝓝 0) :=
    (source_cesaro_defect_tendsto_zero_k3 P hP p hp).comp
      ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- Source lines 3558–3568: by compactness of `Λ_E` (Bolzano–Weierstrass) there is a
subsequence `ν_{φ(n)}` (with `φ(n) ≥ 1`) converging to some `μ ∈ Λ_E`, and `μP = μ`. -/
theorem source_cesaro_compactness_invariant_law_k3 (P : Matrix E E ℝ)
    (hP : P ∈ rowStochastic ℝ E) (p : E → ℝ) (hp : p ∈ stdSimplex ℝ E) :
    IsCompact (stdSimplex ℝ E) ∧
    ∃ μ ∈ stdSimplex ℝ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, 1 ≤ φ n) ∧
      Tendsto (fun n => sourceCesaroLawK3 P p (φ n)) atTop (𝓝 μ) ∧
      Tendsto (fun n => sourceCesaroLawK3 P p (φ n) ᵥ* P - sourceCesaroLawK3 P p (φ n))
        atTop (𝓝 0) ∧
      μ ᵥ* P = μ := by
  obtain ⟨μ, hμ, ψ, hψ, hl⟩ := (isCompact_stdSimplex ℝ E).tendsto_subseq
    (fun n => (source_cesaro_average_mem_simplex_k3 P hP p hp).2 (n + 1) (by omega))
  have hφ : StrictMono fun n => ψ n + 1 := fun _ _ h => Nat.succ_lt_succ (hψ h)
  have hd := (source_cesaro_defect_tendsto_zero_k3 P hP p hp).comp hφ.tendsto_atTop
  have hc : Continuous fun v : E → ℝ => v ᵥ* P - v :=
    (continuous_id.matrix_vecMul continuous_const).sub continuous_id
  have hinv : μ ᵥ* P = μ := sub_eq_zero.mp (tendsto_nhds_unique ((hc.tendsto μ).comp hl) hd)
  exact ⟨isCompact_stdSimplex ℝ E, μ, hμ, fun n => ψ n + 1, hφ, fun n => Nat.le_add_left 1 (ψ n), hl, hd, hinv⟩

/-- Source lines 3570–3571: conversely, if `μ₀` is invariant then `(ν_n)_{n ≥ 1}` is
constant equal to `μ₀`; hence every invariant law is a cluster value of a Cesàro sequence. -/
theorem source_cesaro_invariant_constant_k3 (P : Matrix E E ℝ) (p : E → ℝ) (hp : p ᵥ* P = p) :
    (∀ n : ℕ, 1 ≤ n → sourceCesaroLawK3 P p n = p) ∧
    MapClusterPt p atTop (fun n => sourceCesaroLawK3 P p (n + 1)) := by
  have hk (k : ℕ) : p ᵥ* P ^ k = p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hp]
  have hc : ∀ n : ℕ, 1 ≤ n → sourceCesaroLawK3 P p n = p := by
    intro n hn
    simp only [sourceCesaroLawK3, hk, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine ⟨hc, ?_⟩
  have : (fun n => sourceCesaroLawK3 P p (n + 1)) = fun _ => p := funext fun n => hc _ (by omega)
  rw [this]
  exact (tendsto_const_nhds).mapClusterPt

end Simplex

section Infinite
variable {E : Type*}

/-- The set of laws on `E`, as a subset of `ℝ^E` (product topology). -/
def sourceLawSetK3 (E : Type*) : Set (E → ℝ) := {p | (∀ x, 0 ≤ p x) ∧ HasSum p 1}

/-- Source line 3572: when `E` is infinite, the set of laws remains convex but is not
compact (already in the coarse product topology of `ℝ^E`, hence in any finer one, e.g. `ℓ¹`):
the Dirac masses along an injective sequence converge coordinatewise to `0 ∉ Λ_E`. -/
theorem source_infinite_law_set_convex_not_compact_k3 [Infinite E] :
    Convex ℝ (sourceLawSetK3 E) ∧ ¬ IsCompact (sourceLawSetK3 E) := by
  classical
  constructor
  · rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ a b ha hb hab
    refine ⟨fun x => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp0 x)) (mul_nonneg hb (hq0 x))
    · have := (hp1.const_smul a).add (hq1.const_smul b)
      exact (by simpa [hab] using this : HasSum (fun i => a * p i + b * q i) 1)
  · intro hc
    obtain ⟨e, he⟩ : ∃ e : ℕ → E, Function.Injective e := ⟨_, (Infinite.natEmbedding E).injective⟩
    let δ : ℕ → E → ℝ := fun n => Pi.single (e n) 1
    have hδ (n : ℕ) : δ n ∈ sourceLawSetK3 E := by
      refine ⟨fun x => ?_, ?_⟩
      · by_cases h : x = e n
        · subst h; simp [δ]
        · simp [δ, h]
      · simpa [δ] using hasSum_pi_single (e n) (1 : ℝ)
    have hlim : Tendsto δ atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro x
      have hev : ∀ᶠ n in atTop, e n ≠ x := by
        rw [← Nat.cofinite_eq_atTop]
        exact he.tendsto_cofinite.eventually (Set.finite_singleton x).compl_mem_cofinite
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp [δ, Pi.single_apply, Ne.symm hn]
    have h0 := hc.isClosed.mem_of_tendsto hlim (Eventually.of_forall hδ)
    have := h0.2.unique hasSum_zero
    norm_num at this

end Infinite

end ProSto.Markov
