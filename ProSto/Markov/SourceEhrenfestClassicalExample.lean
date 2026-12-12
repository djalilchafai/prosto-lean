import ProSto.Markov.SourceEhrenfestCountChain
import ProSto.Markov.FiniteAndIidPositiveRecurrence
import ProSto.Markov.SourcePositiveAndNullExamples
import ProSto.Markov.InvariantProbabilityReturnFormula
import ProSto.Markov.KolmogorovFullSourceTheorem
import ProSto.Markov.PeriodSourceCommunication
import ProSto.Markov.NaturalPositivePaths
import ProSto.Markov.InvariantTransientDominatedLimit
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The Ehrenfest urn, `ch-markov.tex` subsection `ss:ehrenfest`, lines 4166–4253.
The chain on `{0,…,d}` is the observed count chain of example `xp:markov`, whose
transition entries are `ehrenfestCountEntry` (`SourceEhrenfestUrnUpdate`). -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

variable {d : ℕ}

/-- Lines 4175–4191: the printed tridiagonal matrix, entry by entry. -/
theorem source_ehrenfest_entry (x y : Fin (d+1)) :
    ehrenfestCountEntry x y =
      if y.val = x.val + 1 then ((d - x.val : ℕ) : ℝ≥0∞) / d
      else if y.val + 1 = x.val then (x.val : ℝ≥0∞) / d else 0 := by
  unfold ehrenfestCountEntry
  by_cases h1 : y.val = x.val + 1
  · rw [ite_eq_left h1, ite_eq_right (show ¬ x.val - 1 = y.val by omega), ite_eq_left h1.symm, zero_add]
  · by_cases h2 : y.val + 1 = x.val
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show x.val - 1 = y.val by omega),
        ite_eq_right (show ¬ x.val + 1 = y.val by omega), add_zero]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬ x.val + 1 = y.val by omega), add_zero]
      by_cases h3 : x.val - 1 = y.val
      · have hx0 : x.val = 0 := by omega
        rw [ite_eq_left h3, hx0]; simp
      · rw [ite_eq_right h3]; simp

/-- Lines 4169–4191: the chain of example `xp:markov` — the observed count of the
labelled two-urn configuration chain, on its original probability space and for an
arbitrary initial configuration law — is a source Markov chain on `{0,…,d}` whose
transition matrix is the printed tridiagonal one. -/
theorem source_ehrenfest_count_chain_matrix {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    (S : SourceMarkovProcess Ω (Finset (Fin d)))
    (hS : ∀ A B, S.transition A B = ehrenfestConfigurationRow A {B}) :
    ∃ R : SourceMarkovProcess Ω (Fin (d+1)), R.measure = S.measure ∧
      R.trajectory = (fun ω n => ehrenfestCount (S.trajectory ω n)) ∧
      ∀ x y, R.transition x y =
        if y.val = x.val + 1 then ((d - x.val : ℕ) : ℝ≥0∞) / d
        else if y.val + 1 = x.val then (x.val : ℝ≥0∞) / d else 0 := by
  obtain ⟨R, hm, ht, _, hK⟩ := ehrenfest_observed_count_chain S hS
  exact ⟨R, hm, ht, fun x y => by rw [hK, source_ehrenfest_entry]⟩

private theorem entry_le (x y : Fin (d+1)) [NeZero d] : ehrenfestCountEntry x y ≠ ⊤ := by
  rw [source_ehrenfest_entry]
  split_ifs <;> simp [ENNReal.div_eq_top_iff, NeZero.ne d]

/-- The real entries. -/
theorem source_ehrenfest_entry_real [NeZero d] (x y : Fin (d+1)) :
    (ehrenfestCountEntry x y).toReal =
      if y.val = x.val + 1 then ((d:ℝ) - x.val) / d
      else if y.val + 1 = x.val then (x.val : ℝ) / d else 0 := by
  have hx : x.val ≤ d := Nat.lt_succ_iff.mp x.isLt
  rw [source_ehrenfest_entry]
  split_ifs
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hx]
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  · rfl

/-- Sum of a row against a test function on `ℕ`, in the reals. -/
private theorem row_sum_real [NeZero d] (x : Fin (d+1)) (g : ℕ → ℝ) :
    ∑ y : Fin (d+1), (ehrenfestCountEntry x y).toReal * g y.val =
      ((d:ℝ) - x.val) / d * g (x.val + 1) + (x.val : ℝ) / d * g (x.val - 1) := by
  have hx : x.val ≤ d := Nat.lt_succ_iff.mp x.isLt
  simp only [source_ehrenfest_entry_real]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = x.val + 1 then ((d:ℝ) - x.val) / d
      else if k + 1 = x.val then (x.val : ℝ) / d else 0) * g k) (d+1)]
  have split (k : ℕ) : (if k = x.val + 1 then ((d:ℝ) - x.val) / d
      else if k + 1 = x.val then (x.val : ℝ) / d else 0) * g k =
      (if k = x.val + 1 then ((d:ℝ) - x.val) / d * g (x.val+1) else 0) +
      (if k = x.val - 1 then (if 1 ≤ x.val then (x.val : ℝ) / d * g (x.val - 1) else 0) else 0) := by
    by_cases h1 : k = x.val + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), add_zero, h1]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      by_cases h2 : k + 1 = x.val
      · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega), show k = x.val - 1 by omega]
      · rw [ite_eq_right h2, zero_mul]
        by_cases h3 : k = x.val - 1
        · rw [ite_eq_left h3, ite_eq_right (by omega)]
        · rw [ite_eq_right h3]
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (show x.val - 1 < d + 1 by omega)]
  by_cases h1 : x.val + 1 < d + 1
  · rw [ite_eq_left h1]
    by_cases h2 : 1 ≤ x.val
    · rw [ite_eq_left h2]
    · have h0 : (x.val : ℝ) = 0 := by exact_mod_cast (show x.val = 0 by omega)
      rw [ite_eq_right h2, h0]; simp
  · have hd' : (x.val : ℝ) = d := by exact_mod_cast (show x.val = d by omega)
    have h2 : 1 ≤ x.val := by have := NeZero.ne d; omega
    rw [ite_eq_right h1, ite_eq_left h2, hd']; simp

/-- The rows are probability vectors. -/
theorem source_ehrenfest_row_sum [NeZero d] (x : Fin (d+1)) :
    ∑' y, ehrenfestCountEntry x y = 1 := by
  rw [tsum_fintype, ← ENNReal.ofReal_toReal (a := ∑ y, ehrenfestCountEntry x y)
    (ENNReal.sum_ne_top.mpr fun y _ => entry_le x y), ENNReal.toReal_sum (fun y _ => entry_le x y)]
  have h := row_sum_real x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [show ((d:ℝ) - x.val) / d + x.val / d = 1 by field_simp; ring, ENNReal.ofReal_one]

/-- Lines 4175–4191, second form: the row is
`((d-x)/d) δ_{x+1} + (x/d) δ_{x-1}` as a law on the integers `ℕ`. -/
theorem source_ehrenfest_row_law [NeZero d] (x : Fin (d+1)) :
    (transitionRowMeasure ehrenfestCountEntry x).map Fin.val =
      (((d - x.val : ℕ) : ℝ≥0∞) / d) • Measure.dirac (x.val + 1) +
        ((x.val : ℝ≥0∞) / d) • Measure.dirac (x.val - 1) := by
  apply Measure.ext_of_singleton
  intro k
  have hx : x.val ≤ d := Nat.lt_succ_iff.mp x.isLt
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · have he : (Fin.val ⁻¹' {k} : Set (Fin (d+1))) = {⟨k, by omega⟩} := by
      ext y; simp [Fin.ext_iff]
    rw [he, source_transitionRowMeasure_singleton, source_ehrenfest_entry]
    simp only
    by_cases h1 : k = x.val + 1
    · rw [ite_eq_left h1, ite_eq_left h1.symm, ite_eq_right (show ¬ x.val - 1 = k by omega), add_zero]
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1), zero_add]
      by_cases h2 : k + 1 = x.val
      · rw [ite_eq_left h2, ite_eq_left (show x.val - 1 = k by omega)]
      · rw [ite_eq_right h2]
        by_cases h3 : x.val - 1 = k
        · have hx0 : x.val = 0 := by omega
          rw [ite_eq_left h3, hx0]; simp
        · rw [ite_eq_right h3]
  · have he : (Fin.val ⁻¹' {k} : Set (Fin (d+1))) = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; omega
    rw [he, measure_empty, ite_eq_right (show ¬ x.val - 1 = k by omega), add_zero]
    by_cases h1 : x.val + 1 = k
    · have : x.val = d := by omega
      rw [ite_eq_left h1, this]; simp
    · rw [ite_eq_right h1]

private theorem entry_pos_up [NeZero d] (x y : Fin (d+1)) (h : y.val = x.val + 1) :
    0 < ehrenfestCountEntry x y := by
  rw [source_ehrenfest_entry, ite_eq_left h]
  have : 0 < d - x.val := by omega
  exact ENNReal.div_pos (by exact_mod_cast this.ne') (ENNReal.natCast_ne_top d)

private theorem entry_pos_down [NeZero d] (x y : Fin (d+1)) (h : y.val + 1 = x.val) :
    0 < ehrenfestCountEntry x y := by
  rw [source_ehrenfest_entry, ite_eq_right (by omega), ite_eq_left h]
  exact ENNReal.div_pos (by exact_mod_cast (show x.val ≠ 0 by omega)) (ENNReal.natCast_ne_top d)

private theorem leads_of_pos {x y : Fin (d+1)} (h : 0 < ehrenfestCountEntry x y) :
    sourceKernelLeads ehrenfestCountEntry x y :=
  ⟨1, one_pos, by rwa [countableKernelPower_one]⟩

private theorem leads_chain [NeZero d] (a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) (hab : a ≠ b) :
    sourceKernelLeads ehrenfestCountEntry (⟨a, by omega⟩ : Fin (d+1)) ⟨b, by omega⟩ := by
  induction b generalizing a with
  | zero =>
    induction a with
    | zero => exact absurd rfl hab
    | succ a ih =>
      have step := leads_of_pos (entry_pos_down (d := d) ⟨a+1, by omega⟩ ⟨a, by omega⟩ rfl)
      by_cases ha0 : a = 0
      · subst ha0; exact step
      · exact sourceKernelLeads_trans _ step (ih (by omega) ha0)
  | succ b ih =>
    by_cases hb' : a = b
    · subst hb'; exact leads_of_pos (entry_pos_up _ _ rfl)
    · have h1 := ih a ha (by omega) hb'
      exact sourceKernelLeads_trans _ h1 (leads_of_pos (entry_pos_up _ _ rfl))

/-- Line 4221: all states communicate (with a positive-time path, also from a
state to itself). -/
theorem source_ehrenfest_irreducible [NeZero d] (x y : Fin (d+1)) :
    sourceKernelLeads ehrenfestCountEntry x y := by
  by_cases hxy : x.val = y.val
  · have hd := NeZero.ne d
    let z : ℕ := if x.val = 0 then 1 else 0
    have hz : z ≤ d := by dsimp [z]; split_ifs <;> omega
    have hxz : x.val ≠ z := by dsimp [z]; split_ifs <;> omega
    have h1 := leads_chain x.val z (by omega) hz hxz
    have h2 := leads_chain z y.val hz (by omega) (by omega)
    simpa using sourceKernelLeads_trans _ h1 h2
  · simpa using leads_chain x.val y.val (by omega) (by omega) hxy

/-- Lines 4221–4222: the chain is irreducible and, the state space being finite,
positive recurrent: every state is recurrent with finite mean return time. -/
theorem source_ehrenfest_irreducible_positive_recurrent [NeZero d] :
    (∀ x y : Fin (d+1), sourceKernelLeads ehrenfestCountEntry x y) ∧
      ∀ x : Fin (d+1), chapterPositiveRecurrent ehrenfestCountEntry source_ehrenfest_row_sum x := by
  refine ⟨source_ehrenfest_irreducible, fun x => ?_⟩
  have h := finite_irreducible_positiveRecurrent ehrenfestCountEntry source_ehrenfest_row_sum
    source_ehrenfest_irreducible x
  exact ⟨(sourceStateRecurrent_iff_actual_return _ _ x).mpr (h.1 x), h.2.1 x⟩

/-- The binomial weights `μ(k) = 2^{-d} binom(d,k)`. -/
def ehrenfestBinomialWeight (d : ℕ) (k : Fin (d+1)) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ d * (d.choose k.val : ℝ≥0∞)

/-- `μ = 2^{-d} ∑ binom(d,k) δ_k` as a measure on `{0,…,d}`. -/
def ehrenfestBinomialMeasure (d : ℕ) : Measure (Fin (d+1)) :=
  ∑ k : Fin (d+1), ehrenfestBinomialWeight d k • Measure.dirac k

theorem ehrenfestBinomialMeasure_singleton (x : Fin (d+1)) :
    ehrenfestBinomialMeasure d {x} = ehrenfestBinomialWeight d x := by
  rw [ehrenfestBinomialMeasure, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hb]
  · simp

/-- Line 4223: `μ` is the binomial law `Bin(d,1/2)` (image on `ℕ`). -/
theorem source_ehrenfest_binomial_is_Bin_half :
    (ehrenfestBinomialMeasure d).map Fin.val = Bin(d, (⟨1/2, by norm_num, by norm_num⟩ : unitInterval)) := by
  set p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩ with hpdef
  have hp : (p : ℝ) = 2⁻¹ := by rw [hpdef]; norm_num
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), binomial_singleton,
    hp]
  by_cases hk : k ≤ d
  · have he : (Fin.val ⁻¹' {k} : Set (Fin (d+1))) = {⟨k, by omega⟩} := by
      ext y; simp [Fin.ext_iff]
    rw [he, ehrenfestBinomialMeasure_singleton, ehrenfestBinomialWeight,
      show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, mul_comm]
  · have he : (Fin.val ⁻¹' {k} : Set (Fin (d+1))) = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; omega
    rw [he, measure_empty, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem ehrenfestBinomialWeight_sum : ∑' k, ehrenfestBinomialWeight d k = 1 := by
  rw [tsum_fintype]
  simp only [ehrenfestBinomialWeight]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (d.choose k : ℝ≥0∞)) (d+1)]
  have h := Nat.sum_range_choose d
  rw [show (∑ k ∈ Finset.range (d+1), (d.choose k : ℝ≥0∞)) = ((2^d : ℕ) : ℝ≥0∞) by
    rw [← h]; push_cast; rfl]
  push_cast
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem ehrenfestBinomialWeight_pos (x : Fin (d+1)) : 0 < ehrenfestBinomialWeight d x := by
  have hx : x.val ≤ d := Nat.lt_succ_iff.mp x.isLt
  unfold ehrenfestBinomialWeight
  exact ENNReal.mul_pos (by simp) (by exact_mod_cast (Nat.choose_pos hx).ne')

theorem ehrenfestBinomialWeight_ne_top (x : Fin (d+1)) : ehrenfestBinomialWeight d x ≠ ⊤ := by
  unfold ehrenfestBinomialWeight
  exact ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)

/-- Detailed balance for the binomial weights. -/
private theorem binomial_detailed_balance [NeZero d] :
    SourceDetailedBalance (ehrenfestBinomialWeight d) ehrenfestCountEntry := by
  have key (a : ℕ) : (d.choose a : ℝ≥0∞) * ((d - a : ℕ) : ℝ≥0∞) =
      (d.choose (a+1) : ℝ≥0∞) * ((a + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (Nat.choose_succ_right_eq d a).symm
  intro x y
  simp only [ehrenfestBinomialWeight, source_ehrenfest_entry]
  by_cases h1 : y.val = x.val + 1
  · rw [ite_eq_left h1, ite_eq_right (show ¬ x.val = y.val + 1 by omega),
      ite_eq_left (show x.val + 1 = y.val by omega), h1, mul_assoc, mul_assoc, ← mul_div_assoc,
      ← mul_div_assoc, key, mul_div_assoc, mul_div_assoc]
  · by_cases h2 : y.val + 1 = x.val
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show x.val = y.val + 1 by omega), ← h2, mul_assoc,
        mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← key, mul_div_assoc, mul_div_assoc]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬ x.val = y.val + 1 by omega),
        ite_eq_right (show ¬ x.val + 1 = y.val by omega)]
      simp

/-- Lines 4222–4224: the binomial law `μ = Bin(d,1/2)` is reversible, hence
invariant. -/
theorem source_ehrenfest_binomial_reversible_invariant [NeZero d] :
    SourceReversibleMeasure ehrenfestCountEntry (ehrenfestBinomialMeasure d) ∧
      chapterInvariantMeasure ehrenfestCountEntry (ehrenfestBinomialMeasure d) ∧
      InvariantENNWeight ehrenfestCountEntry (ehrenfestBinomialWeight d) := by
  have hne : ehrenfestBinomialMeasure d ≠ 0 := by
    intro h
    have := congrArg (fun μ : Measure (Fin (d+1)) => μ {0}) h
    simp only [ehrenfestBinomialMeasure_singleton, FunLike.coe_zero, Pi.zero_apply] at this
    exact (ehrenfestBinomialWeight_pos 0).ne' this
  have hf (x : Fin (d+1)) : ehrenfestBinomialMeasure d {x} ≠ ⊤ := by
    rw [ehrenfestBinomialMeasure_singleton]; exact ehrenfestBinomialWeight_ne_top x
  have db : SourceDetailedBalance (fun x => ehrenfestBinomialMeasure d {x}) ehrenfestCountEntry := by
    simpa only [ehrenfestBinomialMeasure_singleton] using binomial_detailed_balance
  have inv : InvariantENNWeight ehrenfestCountEntry (ehrenfestBinomialWeight d) := by
    intro y
    calc (∑' z, ehrenfestCountEntry z y * ehrenfestBinomialWeight d z)
        = ∑' z, ehrenfestBinomialWeight d y * ehrenfestCountEntry y z := by
          apply tsum_congr; intro z; rw [mul_comm, binomial_detailed_balance z y]
      _ = ehrenfestBinomialWeight d y := by
          rw [ENNReal.tsum_mul_left, source_ehrenfest_row_sum, mul_one]
  refine ⟨⟨hf, hne, db⟩, ⟨hne, hf, ?_⟩, inv⟩
  simpa only [ehrenfestBinomialMeasure_singleton] using inv

/-- Line 4224: `E^x(T*_x) = 1/μ(x) = 2^d / binom(d,x)` for every state `x`. -/
theorem source_ehrenfest_mean_return_time [NeZero d] (x : Fin (d+1)) :
    canonicalMeanReturnTime ehrenfestCountEntry source_ehrenfest_row_sum x =
        (ehrenfestBinomialMeasure d {x})⁻¹ ∧
      canonicalMeanReturnTime ehrenfestCountEntry source_ehrenfest_row_sum x =
        (2 : ℝ≥0∞) ^ d / (d.choose x.val : ℝ≥0∞) := by
  have hrec := (finite_irreducible_positiveRecurrent ehrenfestCountEntry source_ehrenfest_row_sum
    source_ehrenfest_irreducible x).1 x
  have h := invariantWeight_total_eq_mass_mul_meanReturnTime ehrenfestCountEntry
    source_ehrenfest_row_sum (ehrenfestBinomialWeight d)
    source_ehrenfest_binomial_reversible_invariant.2.2 ehrenfestBinomialWeight_ne_top
    ⟨x, ehrenfestBinomialWeight_pos x⟩ source_ehrenfest_irreducible x hrec
  rw [ehrenfestBinomialWeight_sum] at h
  have e : canonicalMeanReturnTime ehrenfestCountEntry source_ehrenfest_row_sum x =
      (ehrenfestBinomialWeight d x)⁻¹ := by
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)
  refine ⟨by rw [ehrenfestBinomialMeasure_singleton]; exact e, ?_⟩
  rw [e, ehrenfestBinomialWeight, ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, inv_inv,
    div_eq_mul_inv]

/-- Lines 4225–4227: for even `d`, the mean return time is minimal at `x = d/2`
and maximal at `x = 0` and `x = d`. (The bounds hold for every `d`, with `d/2`
the integer part.) -/
theorem source_ehrenfest_mean_return_extremes [NeZero d] (x : Fin (d+1)) :
    let m := canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := d))
    m ⟨d/2, by omega⟩ ≤ m x ∧ m x ≤ m 0 ∧ m (Fin.last d) = m 0 := by
  intro m
  have hm (y : Fin (d+1)) : m y = (2 : ℝ≥0∞) ^ d / (d.choose y.val : ℝ≥0∞) :=
    (source_ehrenfest_mean_return_time y).2
  have hx : x.val ≤ d := Nat.lt_succ_iff.mp x.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, hm]
    exact ENNReal.div_le_div_left (by exact_mod_cast Nat.choose_le_middle x.val d) _
  · rw [hm, hm]
    apply ENNReal.div_le_div_left
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one]
    exact_mod_cast Nat.choose_pos hx
  · rw [hm, hm]; simp

/-- Lines 4229–4230: `E^d(T*_d) = E^0(T*_0) = 2^d`. -/
theorem source_ehrenfest_endpoint_mean_return [NeZero d] :
    canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := d)) (Fin.last d) =
        canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := d)) 0 ∧
      canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := d)) 0 =
        (2 : ℝ≥0∞) ^ d := by
  rw [(source_ehrenfest_mean_return_time (Fin.last d)).2, (source_ehrenfest_mean_return_time 0).2]
  simp

private theorem central_ratio_identity (k : ℕ) (hk : 0 < k) :
    ((2:ℝ) ^ (2*k) / ((2*k).choose k : ℝ)) ^ 2 / (Real.pi * k) =
      Real.Wallis.W k * ((2*k+1) / (Real.pi * k)) := by
  rw [Real.Wallis.W_eq_factorial_ratio, Nat.cast_choose ℝ (show k ≤ 2*k by omega),
    show 2*k - k = k by omega]
  have h1 : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h4 : (2 * (k:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Line 4229: Stirling's formula gives `E^{d/2}(T*_{d/2}) ∼ √(π d/2)` as `d → ∞`
along even `d = 2(m+1)`. -/
theorem source_ehrenfest_center_mean_return_asymptotic :
    Tendsto (fun m : ℕ =>
      (canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := 2*(m+1)))
          ⟨(2*(m+1))/2, by omega⟩).toReal /
        Real.sqrt (Real.pi * ((2*(m+1) : ℕ) : ℝ) / 2)) atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun k => (2:ℝ) ^ (2*k) / ((2*k).choose k : ℝ)
  have hval (m : ℕ) :
      (canonicalMeanReturnTime ehrenfestCountEntry (source_ehrenfest_row_sum (d := 2*(m+1)))
          ⟨(2*(m+1))/2, by omega⟩).toReal /
        Real.sqrt (Real.pi * ((2*(m+1) : ℕ) : ℝ) / 2) =
        Real.sqrt (c (m+1) ^ 2 / (Real.pi * ((m+1 : ℕ) : ℝ))) := by
    rw [(source_ehrenfest_mean_return_time _).2]
    simp only
    rw [show 2*(m+1)/2 = m+1 by omega, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ Real.pi * ((m+1:ℕ):ℝ)),
      Real.sqrt_sq (by positivity)]
    congr 2
    push_cast; ring
  simp_rw [hval]
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  apply Tendsto.sqrt
  have hlin : Tendsto (fun k : ℕ => (2*(k:ℝ)+1) / (Real.pi * k)) atTop (𝓝 (2 / Real.pi)) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat).const_add 2).div_const Real.pi
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hprod := Real.Wallis.tendsto_W_nhds_pi_div_two.mul hlin
  rw [show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp] at hprod
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hprod
  apply hshift.congr'
  filter_upwards with m
  exact (central_ratio_identity (m+1) (by omega)).symm

/-- The mean of a row: `∑_y P(x,y) y = (1 - 2/d) x + 1`. -/
theorem source_ehrenfest_row_mean [NeZero d] (x : Fin (d+1)) :
    ∑ y : Fin (d+1), (ehrenfestCountEntry x y).toReal * (y.val : ℝ) = (1 - 2/d) * x.val + 1 := by
  have h := row_sum_real x (fun k => (k : ℝ))
  rw [h]
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rcases Nat.eq_zero_or_pos x.val with h0 | hpos
  · rw [h0]; push_cast; field_simp; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ x.val)]; push_cast; field_simp; ring

private theorem power_ne_top [NeZero d] (n : ℕ) (x y : Fin (d+1)) :
    countableKernelPower ehrenfestCountEntry n x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (countableKernelPower_le_one _ source_ehrenfest_row_sum n x y)

private theorem power_succ_real [NeZero d] (n : ℕ) (x y : Fin (d+1)) :
    (countableKernelPower ehrenfestCountEntry (n+1) x y).toReal =
      ∑ z, (countableKernelPower ehrenfestCountEntry n x z).toReal * (ehrenfestCountEntry z y).toReal := by
  rw [show countableKernelPower ehrenfestCountEntry (n+1) x y =
      ∑' z, countableKernelPower ehrenfestCountEntry n x z * ehrenfestCountEntry z y from rfl,
    tsum_fintype, ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (power_ne_top n x z) (entry_le z y))]
  simp only [ENNReal.toReal_mul]

private theorem power_row_real [NeZero d] (n : ℕ) (x : Fin (d+1)) :
    ∑ y, (countableKernelPower ehrenfestCountEntry n x y).toReal = 1 := by
  have h := countableKernelPower_row_sum _ source_ehrenfest_row_sum n x
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun y _ => power_ne_top n x y), h, ENNReal.toReal_one]

/-- Lines 4241–4247 at the level of kernel powers:
`∑_y Pⁿ(x,y) y = d/2 + (1-2/d)ⁿ (x - d/2)`. -/
theorem source_ehrenfest_power_mean [NeZero d] (n : ℕ) (x : Fin (d+1)) :
    ∑ y, (countableKernelPower ehrenfestCountEntry n x y).toReal * (y.val : ℝ) =
      d/2 + (1 - 2/d)^n * (x.val - d/2) := by
  induction n with
  | zero =>
    simp only [countableKernelPower.eq_1, pow_zero, one_mul]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  | succ n ih =>
    have step : ∑ y, (countableKernelPower ehrenfestCountEntry (n+1) x y).toReal * (y.val : ℝ) =
        ∑ z, (countableKernelPower ehrenfestCountEntry n x z).toReal *
          ∑ y, (ehrenfestCountEntry z y).toReal * (y.val : ℝ) := by
      simp_rw [power_succ_real, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc]
    rw [step]
    simp_rw [source_ehrenfest_row_mean, mul_add, mul_one, Finset.sum_add_distrib, power_row_real]
    have e2 : ∑ z, (countableKernelPower ehrenfestCountEntry n x z).toReal *
        ((1 - 2/(d:ℝ)) * (z.val : ℝ)) = (1 - 2/(d:ℝ)) *
          ∑ z, (countableKernelPower ehrenfestCountEntry n x z).toReal * (z.val : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    rw [e2, ih]
    have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [pow_succ]
    field_simp
    ring

/-- Lines 4241–4243: on the original probability space, for every source chain with
the Ehrenfest transition, `E(X_{n+1} | 𝓕_n) = (1 - 2/d) X_n + 1` almost surely. -/
theorem source_ehrenfest_conditional_mean_next {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    (S : SourceMarkovProcess Ω (Fin (d+1))) (hK : S.transition = ehrenfestCountEntry) (n : ℕ) :
    letI : IsProbabilityMeasure S.measure := S.probability
    S.measure[fun ω => ((S.trajectory ω (n+1)).val : ℝ) | sourceMarkovProcessFiltration S n]
      =ᵐ[S.measure] fun ω => (1 - 2/d) * (S.trajectory ω n).val + 1 := by
  let : IsProbabilityMeasure S.measure := S.probability
  have hi : Integrable (fun ω => ((S.trajectory ω (n+1)).val : ℝ)) S.measure := by
    apply Integrable.of_bound (C := d)
    · exact ((measurable_of_countable (fun z : Fin (d+1) => (z.val : ℝ))).comp
        (sourceMarkovProcess_coordinate_measurable S (n+1))).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.lt_succ_iff.mp (S.trajectory ω (n+1)).isLt
  filter_upwards [sourceMarkovProcess_condExp_integrable_next S n (fun z => (z.val : ℝ)) hi] with ω hω
  rw [hω, sourceMarkovTransitionAverage]
  have hp := transitionRowMeasure_isProbability S.transition S.transition_row_sum (S.trajectory ω n)
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, source_transitionRowMeasure_singleton, hK, smul_eq_mul]
  exact source_ehrenfest_row_mean _

/-- Lines 4244–4247: on the original probability space, conditionally on `X₀ = x`
(an event of positive probability), `E(Xₙ | X₀ = x) = d/2 + (1-2/d)ⁿ (x - d/2)`. -/
theorem source_ehrenfest_conditional_mean {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    (S : SourceMarkovProcess Ω (Fin (d+1))) (hK : S.transition = ehrenfestCountEntry)
    (x : Fin (d+1)) (hx : S.measure {ω | S.trajectory ω 0 = x} ≠ 0) (n : ℕ) :
    ∫ ω, ((S.trajectory ω n).val : ℝ) ∂(S.measure[|{ω | S.trajectory ω 0 = x}]) =
      d/2 + (1 - 2/d)^n * (x.val - d/2) := by
  let : IsProbabilityMeasure S.measure := S.probability
  have h0 := sourceMarkovProcess_coordinate_measurable S 0
  have hn := sourceMarkovProcess_coordinate_measurable S n
  have hA : MeasurableSet {ω | S.trajectory ω 0 = x} := h0 (measurableSet_singleton x)
  have : IsProbabilityMeasure (S.measure[|{ω | S.trajectory ω 0 = x}]) := cond_isProbabilityMeasure hx
  have hm := integral_map (μ := S.measure[|{ω | S.trajectory ω 0 = x}])
    (φ := fun ω => S.trajectory ω n) (f := fun z : Fin (d+1) => (z.val : ℝ)) hn.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable
  rw [← hm, integral_fintype Integrable.of_finite]
  rw [← source_ehrenfest_power_mean n x]
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hn (measurableSet_singleton y),
    cond_apply hA]
  congr 2
  have hj := sourceMarkovProcess_initial_final_joint S n x y
  have hi := S.initial_atom x
  rw [show {ω | S.trajectory ω 0 = x} ∩ (fun ω => S.trajectory ω n) ⁻¹' {y} =
      {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} from rfl, hj, ← hi, ← mul_assoc,
    ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul, hK]

/-- Line 4245 (limit `→ d/2`), under the source's standing assumption `d > 1`
(example `xp:markov`, line 531). -/
theorem source_ehrenfest_mean_limit (hd : 2 ≤ d) (x : ℕ) :
    Tendsto (fun n : ℕ => (d:ℝ)/2 + (1 - 2/d)^n * (x - d/2)) atTop (𝓝 ((d:ℝ)/2)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : |(1:ℝ) - 2/d| < 1 := by
    rw [abs_lt]; constructor
    · have : 2/(d:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd'
      linarith
    · have : 0 < 2/(d:ℝ) := by positivity
      linarith
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1).mul_const ((x:ℝ) - d/2)
  rw [zero_mul] at this
  simpa using this.const_add ((d:ℝ)/2)

/-- Remark (not an erratum, since the source assumes `d > 1`): the hypothesis is
needed for the limit at line 4245; for `d = 1` and `x = 0` the means
`d/2 + (1-2/d)ⁿ (x - d/2)` alternate between `0` and `1`. -/
theorem source_ehrenfest_mean_limit_fails_d_one :
    (∀ n : ℕ, ((1:ℕ):ℝ)/2 + (1 - 2/((1:ℕ):ℝ))^n * (((0:ℕ):ℝ) - ((1:ℕ):ℝ)/2) =
        if Even n then 0 else 1) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/2 +
        (1 - 2/((1:ℕ):ℝ))^n * (((0:ℕ):ℝ) - ((1:ℕ):ℝ)/2)) atTop (𝓝 l) := by
  have e (n : ℕ) : ((1:ℕ):ℝ)/2 + (1 - 2/((1:ℕ):ℝ))^n * (((0:ℕ):ℝ) - ((1:ℕ):ℝ)/2) =
      if Even n then 0 else 1 := by
    norm_num
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, ite_eq_left h]; norm_num
    · rw [h.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.mpr h)]; norm_num
  refine ⟨e, ?_⟩
  rintro ⟨l, hl⟩
  simp_rw [e] at hl
  have t0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have t1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have ev := hl.comp t0
  have od := hl.comp t1
  have e0 : (fun n : ℕ => if Even n then (0:ℝ) else 1) ∘ (fun n => 2 * n) = fun _ => 0 := by
    funext n; simp
  have e1 : (fun n : ℕ => if Even n then (0:ℝ) else 1) ∘ (fun n => 2 * n + 1) = fun _ => 1 := by
    funext n; simp
  rw [e0] at ev; rw [e1] at od
  have := tendsto_nhds_unique (tendsto_const_nhds) ev
  have := tendsto_nhds_unique (tendsto_const_nhds) od
  linarith

section Period
variable {E : Type*} [Countable E] [DecidableEq E]

private theorem real_positive_path_iff' (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (n : ℕ) (a b : E) :
    0 < realKernelPower K n a b ↔ PositiveTransitionSequence K a b n := by
  rw [realKernelPower_pos_iff_countableKernelPower_pos K hk
    (realKernelPower_bounds_and_convolution_summable K hk hr).2]
  exact ⟨positive_transition_sequence_of_iterate_pos K n a b,
    iterate_pos_of_positive_transition_sequence K⟩

end Period

private theorem flip_parity [NeZero d] (a b : Fin (d+1)) (h : ehrenfestCountEntry a b ≠ 0) :
    (b.val : ZMod 2) = (a.val : ZMod 2) + 1 := by
  rw [source_ehrenfest_entry] at h
  by_cases h1 : b.val = a.val + 1
  · rw [h1]; push_cast; ring
  · rw [ite_eq_right h1] at h
    by_cases h2 : b.val + 1 = a.val
    · rw [← h2]; push_cast; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
    · rw [ite_eq_right h2] at h; exact absurd rfl h

private theorem power_parity [NeZero d] (n : ℕ) (x y : Fin (d+1))
    (h : countableKernelPower ehrenfestCountEntry n x y ≠ 0) :
    (y.val : ZMod 2) = (x.val : ZMod 2) + n := by
  induction n generalizing y with
  | zero =>
    simp only [countableKernelPower.eq_1, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    subst h; simp
  | succ n ih =>
    change (∑' z, _ * _) ≠ 0 at h
    obtain ⟨z, hz⟩ := (tsum_eq_zero_iff.not).mp h |> not_forall.mp
    rw [flip_parity z y (right_ne_zero_of_mul hz), ih z (left_ne_zero_of_mul hz)]
    push_cast; ring

/-- Line 4248: the period of every state is `2`. -/
theorem source_ehrenfest_period_two [NeZero d] (x : Fin (d+1)) :
    sourceKernelPeriod (fun a b : Fin (d+1) => (ehrenfestCountEntry a b).toReal) x = 2 := by
  set K := fun a b : Fin (d+1) => (ehrenfestCountEntry a b).toReal
  have hk (a b : Fin (d+1)) : 0 ≤ K a b := ENNReal.toReal_nonneg
  have hr (a : Fin (d+1)) : ∑' b, K a b = 1 := by
    have rs := source_ehrenfest_row_sum a
    rw [tsum_fintype] at rs
    rw [tsum_fintype, ← ENNReal.toReal_sum (fun b _ => entry_le a b), rs, ENNReal.toReal_one]
  have pos (a b : Fin (d+1)) (h : 0 < ehrenfestCountEntry a b) : 0 < K a b :=
    ENNReal.toReal_pos h.ne' (entry_le a b)
  have path {a b : Fin (d+1)} {n : ℕ} (h : PositiveTransitionSequence K a b n) :
      (b.val : ZMod 2) = (a.val : ZMod 2) + n := by
    induction h with
    | nil => simp
    | snoc _ he ih =>
      rw [flip_parity _ _ (ENNReal.toReal_pos_iff.mp he).1.ne', ih]; push_cast; ring
  have hd := NeZero.ne d
  -- a neighbour of x
  obtain ⟨z, hxz, hzx⟩ : ∃ z : Fin (d+1), 0 < ehrenfestCountEntry x z ∧ 0 < ehrenfestCountEntry z x := by
    by_cases hx : x.val < d
    · refine ⟨⟨x.val+1, by omega⟩, entry_pos_up _ _ rfl, entry_pos_down _ _ rfl⟩
    · refine ⟨⟨x.val-1, by omega⟩, entry_pos_down _ _ (by simp; omega),
        entry_pos_up _ _ (by simp; omega)⟩
  have two : 2 ∈ PositiveRealReturnTime K x := by
    refine ⟨by decide, (real_positive_path_iff' K hk hr 2 x x).mpr ?_⟩
    exact ((PositiveTransitionSequence.nil x).snoc (pos _ _ hxz)).snoc (pos _ _ hzx)
  have gcd := sourceKernelPeriod_gcd_of_nonempty K x ⟨2, two⟩
  refine Nat.dvd_antisymm ((gcd _).mpr dvd_rfl 2 two) ((gcd _).mp ?_)
  intro n hn
  have h := path ((real_positive_path_iff' K hk hr n x x).mp hn.2)
  simpa [ZMod.natCast_eq_zero_iff] using h

/-- Line 4249: with a deterministic initial condition `X₀ = x`, the law of `Xₙ`
on the original space does not converge: the atoms `P(Xₙ = y)` cannot all converge
(on the finite discrete space `{0,…,d}` this is convergence in law). -/
theorem source_ehrenfest_no_convergence_in_law {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    (S : SourceMarkovProcess Ω (Fin (d+1))) (hK : S.transition = ehrenfestCountEntry)
    (x : Fin (d+1)) (hx : S.measure {ω | S.trajectory ω 0 = x} = 1) :
    (∀ n y, S.measure {ω | S.trajectory ω n = y} = countableKernelPower ehrenfestCountEntry n x y) ∧
      ¬ ∃ ν : Fin (d+1) → ℝ≥0∞, ∀ y,
        Tendsto (fun n => S.measure {ω | S.trajectory ω n = y}) atTop (𝓝 (ν y)) := by
  let : IsProbabilityMeasure S.measure := S.probability
  have law (n : ℕ) (y : Fin (d+1)) :
      S.measure {ω | S.trajectory ω n = y} = countableKernelPower ehrenfestCountEntry n x y := by
    have hae : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 = x := by
      have hm : MeasurableSet {ω | S.trajectory ω 0 = x} :=
        sourceMarkovProcess_coordinate_measurable S 0 (measurableSet_singleton x)
      have hc : S.measure {ω | S.trajectory ω 0 = x}ᶜ = 0 := (prob_compl_eq_zero_iff hm).mpr hx
      rw [ae_iff]
      exact hc
    have he : S.measure {ω | S.trajectory ω n = y} =
        S.measure {ω | S.trajectory ω 0 = x ∧ S.trajectory ω n = y} := by
      apply measure_congr
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [he, sourceMarkovProcess_initial_final_joint, ← S.initial_atom, hx, one_mul, hK]
  refine ⟨law, ?_⟩
  rintro ⟨ν, hν⟩
  let A : Finset (Fin (d+1)) := Finset.univ.filter (fun y => (y.val : ZMod 2) = (x.val : ZMod 2))
  have mass (n : ℕ) : ∑ y ∈ A, countableKernelPower ehrenfestCountEntry n x y =
      if Even n then 1 else 0 := by
    have total := countableKernelPower_row_sum _ source_ehrenfest_row_sum n x
    rw [tsum_fintype, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => (y.val : ZMod 2) = (x.val : ZMod 2))] at total
    have par (y : Fin (d+1)) (hy : countableKernelPower ehrenfestCountEntry n x y ≠ 0) :
        ((y.val : ZMod 2) = (x.val : ZMod 2) ↔ Even n) := by
      rw [power_parity n x y hy, add_eq_left, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
    split_ifs with hn
    · have hb : ∑ y ∈ Finset.univ.filter
          (fun y : Fin (d+1) => ¬ (y.val : ZMod 2) = (x.val : ZMod 2)),
          countableKernelPower ehrenfestCountEntry n x y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        simp only [Finset.mem_filter] at hy
        by_contra h0
        exact hy.2 ((par y h0).mpr hn)
      rw [hb, add_zero] at total
      exact total
    · apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter, A] at hy
      by_contra h0
      exact hn ((par y h0).mp hy.2)
  have conv : Tendsto (fun n => ∑ y ∈ A, countableKernelPower ehrenfestCountEntry n x y) atTop
      (𝓝 (∑ y ∈ A, ν y)) := by
    apply tendsto_finsetSum
    intro y _
    simpa only [law] using hν y
  simp_rw [mass] at conv
  have t0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have t1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have ev := conv.comp t0
  have od := conv.comp t1
  have e0 : (fun n : ℕ => if Even n then (1:ℝ≥0∞) else 0) ∘ (fun n => 2 * n) = fun _ => 1 := by
    funext n; simp
  have e1 : (fun n : ℕ => if Even n then (1:ℝ≥0∞) else 0) ∘ (fun n => 2 * n + 1) = fun _ => 0 := by
    funext n; simp
  rw [e0] at ev; rw [e1] at od
  have h1 := tendsto_nhds_unique tendsto_const_nhds ev
  have h2 := tendsto_nhds_unique tendsto_const_nhds od
  exact one_ne_zero (h1.trans h2.symm)

private lemma uniformOfFinset_univ_apply_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) :
    Measure.uniformOfFinset (Finset.univ : Finset α) s =
      ∑ a, s.indicator (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) a := by
  classical
  rw [Measure.uniformOfFinset, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul, Finset.card_univ]
  by_cases ha : a ∈ s <;> simp [ha]

/-- The lazy Ehrenfest kernel of lines 4250–4252: once the ball is chosen, a fair coin
decides which urn receives it, so the ball changes urn with probability `1/2`. -/
def ehrenfestLazyEntry (x y : Fin (d+1)) : ℝ≥0∞ :=
  2⁻¹ * ehrenfestCountEntry x y + 2⁻¹ * (if x = y then 1 else 0)

/-- The lazy kernel is the count law of the modified urn move: choose a ball
uniformly and, independently, a fair coin; on heads the ball goes to the other urn,
on tails it is put back where it was. -/
theorem source_ehrenfest_lazy_count_law [NeZero d] (A : Finset (Fin d)) (y : Fin (d+1)) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin d × Bool))).map
        (fun p => ehrenfestCount (if p.2 then ehrenfestMove A p.1 else A)) {y} =
      ehrenfestLazyEntry (ehrenfestCount A) y := by
  classical
  have hd : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    uniformOfFinset_univ_apply_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hu := ehrenfest_uniform_particle_count_law A y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    uniformOfFinset_univ_apply_eq_sum] at hu
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.card_fin] at hu
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.sum_add_distrib]
  have split : ((d : ℝ≥0∞) * 2)⁻¹ = 2⁻¹ * (d : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hd) (Or.inl (by simp)), mul_comm]
  unfold ehrenfestLazyEntry
  rw [← hu, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [split]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs with h1
    · rw [Nat.cast_mul, Nat.cast_ofNat, split, ← mul_assoc, mul_comm (d : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hd (by simp),
        mul_one]
    · simp

theorem source_ehrenfest_lazy_row_sum [NeZero d] (x : Fin (d+1)) :
    ∑' y, ehrenfestLazyEntry x y = 1 := by
  unfold ehrenfestLazyEntry
  have hi : ∑' i : Fin (d+1), (if x = i then (1:ℝ≥0∞) else 0) = 1 := by
    rw [tsum_fintype]; simp
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, source_ehrenfest_row_sum,
    hi, mul_one, ENNReal.inv_two_add_inv_two]

/-- Lines 4250–4253: the lazy chain is aperiodic, and its invariant measure is
unchanged: the binomial law `Bin(d,1/2)` remains reversible (hence invariant). -/
theorem source_ehrenfest_lazy_aperiodic_reversible [NeZero d] :
    (∀ x : Fin (d+1), sourceKernelPeriod (fun a b => (ehrenfestLazyEntry a b).toReal) x = 1) ∧
    SourceReversibleMeasure ehrenfestLazyEntry (ehrenfestBinomialMeasure d) ∧
      chapterInvariantMeasure ehrenfestLazyEntry (ehrenfestBinomialMeasure d) := by
  have db0 := source_ehrenfest_binomial_reversible_invariant (d := d)
  have db : SourceDetailedBalance (fun x => ehrenfestBinomialMeasure d {x}) ehrenfestLazyEntry := by
    intro x y
    have h := db0.1.2.2 x y
    unfold ehrenfestLazyEntry
    rw [mul_add, mul_add, mul_left_comm, h, mul_left_comm]
    congr 1
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]; simp
  have hr := source_ehrenfest_lazy_row_sum (d := d)
  refine ⟨fun x => ?_, ⟨db0.1.1, db0.1.2.1, db⟩, ⟨db0.1.2.1, db0.1.1, fun y => ?_⟩⟩
  · set K := fun a b : Fin (d+1) => (ehrenfestLazyEntry a b).toReal
    have hfin (a b : Fin (d+1)) : ehrenfestLazyEntry a b ≠ ⊤ := by
      unfold ehrenfestLazyEntry
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (entry_le a b),
        ENNReal.mul_ne_top (by simp) (by split_ifs <;> simp)⟩
    have hk (a b : Fin (d+1)) : 0 ≤ K a b := ENNReal.toReal_nonneg
    have hrr (a : Fin (d+1)) : ∑' b, K a b = 1 := by
      have rs := hr a
      rw [tsum_fintype] at rs
      rw [tsum_fintype, ← ENNReal.toReal_sum (fun b _ => hfin a b), rs, ENNReal.toReal_one]
    have one : 1 ∈ PositiveRealReturnTime K x := by
      refine ⟨one_pos, (real_positive_path_iff' K hk hrr 1 x x).mpr ?_⟩
      refine (PositiveTransitionSequence.nil x).snoc (ENNReal.toReal_pos ?_ (hfin x x))
      unfold ehrenfestLazyEntry
      simp
    have gcd := sourceKernelPeriod_gcd_of_nonempty K x ⟨1, one⟩
    exact Nat.dvd_one.mp ((gcd _).mpr dvd_rfl 1 one)
  · calc (∑' z, ehrenfestLazyEntry z y * ehrenfestBinomialMeasure d {z})
        = ∑' z, ehrenfestBinomialMeasure d {y} * ehrenfestLazyEntry y z := by
          apply tsum_congr; intro z; rw [mul_comm, db z y]
      _ = ehrenfestBinomialMeasure d {y} := by rw [ENNReal.tsum_mul_left, hr, mul_one]

end ProSto.Markov
