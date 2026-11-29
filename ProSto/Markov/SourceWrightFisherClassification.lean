import ProSto.Markov.SourceWrightFisherMarkov
import ProSto.Markov.SourceFiniteInvariantTransientStates
import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.NaturalPositivePaths

/-! The Wright–Fisher chain, `ch-markov.tex` subsection `ss:wf`, lines 4282–4313:
binomial transition matrix, absorbing endpoints, transient interior, and the
invariant laws. The population size `d` of the source is `N` here (`N ≥ 1`), and the
transition rows are the resampling laws `wrightFisherRow` of example `xp:markov`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {N : ℕ} [NeZero N]

/-- The Wright–Fisher kernel. -/
def wrightFisherKernel (N : ℕ) [NeZero N] (x y : Fin (N+1)) : ℝ≥0∞ := wrightFisherRow x {y}

theorem wrightFisherKernel_row_sum (x : Fin (N+1)) : ∑' y, wrightFisherKernel N x y = 1 := by
  have : IsProbabilityMeasure (wrightFisherRow x) := by
    constructor
    simp
  exact probabilityMeasure_atom_sum _ this

/-- Lines 4304–4309: `Loi(X_{n+1} | X_n = x) = Bin(d, x/d)`, i.e.
`P(x,y) = binom(d,y) (x/d)^y (1 - x/d)^{d-y}`. -/
theorem source_wright_fisher_matrix (x y : Fin (N+1)) :
    wrightFisherKernel N x y = Bin(N, wrightFisherFrequency x) {y.val} ∧
    (wrightFisherKernel N x y).toReal =
      (N.choose y.val : ℝ) * ((x.val : ℝ) / N) ^ y.val * (1 - (x.val : ℝ) / N) ^ (N - y.val) := by
  have h1 : wrightFisherKernel N x y = Bin(N, wrightFisherFrequency x) {y.val} := by
    rw [← wrightFisherRow_binomial x, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _), wrightFisherKernel]
    congr 1
    ext z; simp [Fin.ext_iff]
  refine ⟨h1, ?_⟩
  rw [h1, binomial_singleton, ENNReal.toReal_ofReal (by
    have := binomial_nonneg (n := N) (p := wrightFisherFrequency x) (k := y.val)
    exact this)]
  rfl

private theorem entry_formula (x y : Fin (N+1)) :
    wrightFisherKernel N x y = ENNReal.ofReal
      ((N.choose y.val : ℝ) * ((x.val : ℝ) / N) ^ y.val * (1 - (x.val : ℝ) / N) ^ (N - y.val)) := by
  rw [(source_wright_fisher_matrix x y).1, binomial_singleton]; rfl

/-- Lines 4310 and 4312: the rows at the endpoints are `δ₀ = Bin(d,0)` and `δ_d = Bin(d,1)`;
the states `0` and `d` are absorbing. -/
theorem source_wright_fisher_endpoint_rows (y : Fin (N+1)) :
    wrightFisherKernel N 0 y = (if y = 0 then 1 else 0) ∧
      wrightFisherKernel N (Fin.last N) y = (if y = Fin.last N then 1 else 0) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have yle : y.val ≤ N := Nat.lt_succ_iff.mp y.isLt
  constructor
  · rw [entry_formula]
    by_cases hy : y = 0
    · subst hy; simp
    · have : y.val ≠ 0 := fun h => hy (Fin.ext h)
      rw [if_neg hy]; simp [zero_pow this]
  · rw [entry_formula]
    by_cases hy : y = Fin.last N
    · subst hy; simp [hN]
    · have : N - y.val ≠ 0 := by
        have : y.val ≠ N := fun h => hy (Fin.ext h)
        omega
      rw [if_neg hy]; simp [hN, zero_pow this]

private theorem absorbing_power (a : Fin (N+1)) (ha : ∀ y, wrightFisherKernel N a y = if y = a then 1 else 0)
    (n : ℕ) (y : Fin (N+1)) :
    countableKernelPower (wrightFisherKernel N) n a y = if a = y then 1 else 0 := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    change (∑' z, _ * _) = _
    simp_rw [ih]
    rw [tsum_eq_single a (fun z hz => by simp [Ne.symm hz])]
    simp only [if_true, one_mul, ha]
    by_cases h : y = a
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem endpoint_absorbing (a : Fin (N+1)) (ha : a = 0 ∨ a = Fin.last N) :
    ∀ y, wrightFisherKernel N a y = if y = a then 1 else 0 := by
  intro y
  rcases ha with rfl | rfl
  · exact (source_wright_fisher_endpoint_rows y).1
  · exact (source_wright_fisher_endpoint_rows y).2

private theorem interior_pos (x y : Fin (N+1)) (h0 : 0 < x.val) (h1 : x.val < N) :
    0 < wrightFisherKernel N x y := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : (0 : ℝ) < x.val / N := div_pos (by exact_mod_cast h0) hN
  have hq : (0 : ℝ) < 1 - x.val / N := by
    rw [sub_pos, div_lt_one hN]; exact_mod_cast h1
  have yle : y.val ≤ N := Nat.lt_succ_iff.mp y.isLt
  rw [entry_formula, ENNReal.ofReal_pos]
  have : (0 : ℝ) < N.choose y.val := by exact_mod_cast Nat.choose_pos yle
  positivity

/-- Lines 4310–4311: the endpoints `0` and `d` are absorbing hence recurrent, while the
states `1,…,d-1` communicate with each other and are all transient. -/
theorem source_wright_fisher_classification :
    sourceStateRecurrent (wrightFisherKernel N) wrightFisherKernel_row_sum 0 ∧
    sourceStateRecurrent (wrightFisherKernel N) wrightFisherKernel_row_sum (Fin.last N) ∧
    (∀ x y : Fin (N+1), 0 < x.val → x.val < N → 0 < y.val → y.val < N →
      sourceKernelCommunicates (wrightFisherKernel N) x y) ∧
    (∀ x : Fin (N+1), 0 < x.val → x.val < N →
      sourceStateTransient (wrightFisherKernel N) wrightFisherKernel_row_sum x) := by
  have hrecur (a : Fin (N+1)) (ha : a = 0 ∨ a = Fin.last N) :
      sourceStateRecurrent (wrightFisherKernel N) wrightFisherKernel_row_sum a := by
    rw [sourceStateRecurrent_iff_green]
    have h1 (n : ℕ) : countableKernelPower (wrightFisherKernel N) n a a = 1 := by
      rw [absorbing_power a (endpoint_absorbing a ha) n a, if_pos rfl]
    change (∑' n, countableKernelPower (wrightFisherKernel N) n a a) = ⊤
    simp_rw [h1]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  refine ⟨hrecur 0 (Or.inl rfl), hrecur _ (Or.inr rfl), fun x y hx0 hx1 hy0 hy1 => ?_, fun x hx0 hx1 => ?_⟩
  · right
    exact ⟨⟨1, one_pos, by rw [countableKernelPower_one]; exact interior_pos x y hx0 hx1⟩,
      ⟨1, one_pos, by rw [countableKernelPower_one]; exact interior_pos y x hy0 hy1⟩⟩
  · apply canonical_oneWayAccessibility_transient_source _ _ x 0
    · exact ⟨1, one_pos, by rw [countableKernelPower_one]; exact interior_pos x 0 hx0 hx1⟩
    · rintro ⟨n, -, hn⟩
      rw [absorbing_power 0 (endpoint_absorbing 0 (Or.inl rfl)) n x,
        if_neg (fun h => by rw [← h] at hx0; exact lt_irrefl _ hx0)] at hn
      exact lt_irrefl _ hn

/-- Lines 4311–4313: the invariant laws are exactly the convex combinations of
`δ₀ = Bin(d,0)` and `δ_d = Bin(d,1)`. -/
theorem source_wright_fisher_invariant_laws (μ : Measure (Fin (N+1))) [IsProbabilityMeasure μ] :
    InvariantENNWeight (wrightFisherKernel N) (fun z => μ {z}) ↔
      ∃ a : ℝ≥0∞, a ≤ 1 ∧ μ = a • Measure.dirac 0 + (1 - a) • Measure.dirac (Fin.last N) := by
  have hN := NeZero.ne N
  have h0N : (0 : Fin (N+1)) ≠ Fin.last N := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  constructor
  · intro hinv
    have ht := (finite_invariant_measure_transient_targets (wrightFisherKernel N)
      wrightFisherKernel_row_sum μ hinv).1
    have hcl := source_wright_fisher_classification (N := N)
    have zero (y : Fin (N+1)) (hy0 : y ≠ 0) (hyN : y ≠ Fin.last N) : μ {y} = 0 := by
      have h0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 (Fin.ext h))
      have h1 : y.val < N := by
        have := Nat.lt_succ_iff.mp y.isLt
        have : y.val ≠ N := fun h => hyN (Fin.ext h)
        omega
      exact (ht y (hcl.2.2.2 y h0 h1)).2.2
    have total : μ {0} + μ {Fin.last N} = 1 := by
      have h := probabilityMeasure_atom_sum μ inferInstance
      rw [tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0N.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero (fun y hy => by
          simp only [Finset.mem_erase] at hy
          exact zero y hy.2.1 hy.1), add_zero] at h
      exact h
    refine ⟨μ {0}, ?_, ?_⟩
    · rw [← total]; exact le_self_add
    · apply Measure.ext_of_singleton
      intro y
      have hN' : 1 - μ {0} = μ {Fin.last N} := by
        rw [← total, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, hN']
      by_cases hy0 : y = 0
      · subst hy0; simp [hN]
      · by_cases hyN : y = Fin.last N
        · subst hyN; simp [hN]
        · rw [if_neg (Ne.symm hy0), if_neg (Ne.symm hyN), add_zero, zero y hy0 hyN]
  · rintro ⟨a, _, rfl⟩
    intro y
    have hw (z : Fin (N+1)) : (a • Measure.dirac (0 : Fin (N+1)) +
        (1 - a) • Measure.dirac (Fin.last N)) {z} =
        (if z = 0 then a else 0) + (if z = Fin.last N then 1 - a else 0) := by
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
      simp only [eq_comm]
    simp_rw [hw, mul_add, mul_ite, mul_zero]
    rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq, (source_wright_fisher_endpoint_rows y).1,
      (source_wright_fisher_endpoint_rows y).2]
    by_cases hy0 : y = 0
    · subst hy0; simp [h0N]
    · by_cases hyN : y = Fin.last N
      · subst hyN; simp [Ne.symm h0N]
      · simp [hy0, hyN]

/-- Lines 4282–4309 on the original probability space: the resampling chain of
example `xp:markov` (driven by an independent initial count and independent uniform
rows) is a source chain whose transition is the binomial matrix. -/
theorem source_wright_fisher_original_chain_matrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : (j : ℕ) → Ω → WrightFisherDriver N j) (hm : ∀ j, Measurable (V j))
    (hi : iIndepFun V μ)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) μ) :
    ∃ S : SourceMarkovProcess Ω (Fin (N+1)), S.measure = μ ∧
      S.trajectory = (fun ω => wrightFisherPath (fun j => V j ω)) ∧
      ∀ x y, (S.transition x y).toReal =
        (N.choose y.val : ℝ) * ((x.val : ℝ) / N) ^ y.val * (1 - (x.val : ℝ) / N) ^ (N - y.val) := by
  obtain ⟨S, hS, ht, -, -, hK⟩ := wrightFisher_original_chain μ V hm hi hu
  refine ⟨S, hS, ht, fun x y => ?_⟩
  rw [hK]
  exact (source_wright_fisher_matrix x y).2

end ProSto.Markov
