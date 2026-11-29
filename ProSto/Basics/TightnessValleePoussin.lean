import Mathlib

/-!
# Tightness and a compact-sublevel potential

Source: `ch-rappels.tex`, theorem `tension` and its proof, lines 1005–1066.
The forward proof uses the source's increasing finite unions of compact sets
and the potential formed by summing the indicators of their complements.
The reverse proof is the source's Markov estimate on a compact sublevel set.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Basics

variable {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]
  [BorelSpace E] [T2Space E]

/-- Uniform tightness as stated in the source: every positive finite error
has one compact set whose complement has at most that mass for each measure. -/
def IsTightFamily (μ : ι → Measure E) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
    ∃ K : Set E, IsCompact K ∧ ∀ i, μ i Kᶜ ≤ ε

/-- A measurable nonnegative extended-valued function with compact finite
sublevel sets and uniformly bounded integrals. -/
def HasCompactSublevelPotential (μ : ι → Measure E) : Prop :=
  ∃ φ : E → ℝ≥0∞, Measurable φ ∧
    (∀ r : ℝ≥0∞, r ≠ ∞ → IsCompact {x | φ x ≤ r}) ∧
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∫⁻ x, φ x ∂μ i ≤ C

private noncomputable def tightnessError (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)

private theorem tightnessError_pos (n : ℕ) : tightnessError n ≠ 0 := by
  simp [tightnessError]

private theorem tightnessError_ne_top (n : ℕ) : tightnessError n ≠ ∞ := by
  simp [tightnessError]

private theorem tightnessError_tsum : (∑' n, tightnessError n) = 1 := by
  simp_rw [tightnessError]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The two conditions in the course's theorem `tension` are equivalent.
All sublevel sets are required only for finite levels, since the level `∞`
would be the whole space and need not be compact. -/
theorem isTightFamily_iff_hasCompactSublevelPotential
    (μ : ι → Measure E) :
    IsTightFamily μ ↔ HasCompactSublevelPotential μ := by
  constructor
  · intro hTight
    classical
    choose K₀ hK₀ hTail₀ using fun n =>
      hTight (tightnessError n) (tightnessError_pos n) (tightnessError_ne_top n)
    let K : ℕ → Set E := fun n => ⋃ k ∈ Finset.range (n + 1), K₀ k
    have hKcompact (n : ℕ) : IsCompact (K n) := by
      have hrepr : K n = ⋃ k : {j // j ∈ Finset.range (n + 1)}, K₀ k.1 := by
        ext x
        simp [K]
      rw [hrepr]
      exact isCompact_iUnion fun k => hK₀ k.1
    have hK0sub (n : ℕ) : K₀ n ⊆ K n := by
      intro x hx
      simp only [K, Set.mem_iUnion]
      exact ⟨n, ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hx⟩⟩
    have hKmono {m n : ℕ} (hmn : m ≤ n) : K m ⊆ K n := by
      intro x hx
      simp only [K, Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk⟩ := hx
      obtain ⟨hk, hxk⟩ := hk
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      exact ⟨k, ⟨Finset.mem_range.mpr (by omega), hxk⟩⟩
    let term : ℕ → E → ℝ≥0∞ := fun n => (K n)ᶜ.indicator (fun _ => (1 : ℝ≥0∞))
    let φ : E → ℝ≥0∞ := fun x => ∑' n, term n x
    have hTermMeas (n : ℕ) : Measurable (term n) := by
      apply measurable_const.indicator
      exact (hKcompact n).isClosed.isOpen_compl.measurableSet
    have hφMeas : Measurable φ := by
      change Measurable (fun x => ∑' n, term n x)
      exact Measurable.ennreal_tsum hTermMeas
    have hTermLsc (n : ℕ) : LowerSemicontinuous (term n) := by
      change LowerSemicontinuous
        ((K n)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)))
      exact (hKcompact n).isClosed.isOpen_compl.lowerSemicontinuous_indicator (by simp)
    have hφLsc : LowerSemicontinuous φ := by
      change LowerSemicontinuous (fun x => ∑' n, term n x)
      exact lowerSemicontinuous_tsum hTermLsc
    have hφLowerOutside (n : ℕ) (x : E) (hx : x ∉ K n) :
        (n + 1 : ℝ≥0∞) ≤ φ x := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : term k x = 1 := by
        have hkn : k ≤ n := by
          have := Finset.mem_range.mp hk
          omega
        have hnot : x ∉ K k := fun hx' => hx (hKmono hkn hx')
        simp [term, hnot]
      calc
        (n + 1 : ℝ≥0∞) = ∑ k ∈ Finset.range (n + 1), term k x := by
          have hsum : (∑ k ∈ Finset.range (n + 1), term k x) =
              ∑ k ∈ Finset.range (n + 1), (1 : ℝ≥0∞) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hterm k hk
          rw [hsum]
          simp
        _ ≤ ∑' k, term k x := ENNReal.sum_le_tsum (Finset.range (n + 1))
    /- The source's explicit sublevel identity: the integer-level sublevel
    is exactly the corresponding finite union of compact sets. -/
    have hφLevel (n : ℕ) : {x | φ x ≤ n} = K n := by
      ext x
      constructor
      · intro hx
        by_contra hxK
        have hLower := hφLowerOutside n x hxK
        have hlt : (n : ℝ≥0∞) < (n + 1 : ℝ≥0∞) := by norm_cast; omega
        exact (not_le_of_gt hlt) (le_trans hLower hx)
      · intro hx
        have hzero (k : ℕ) (hk : k ∉ Finset.range n) : term k x = 0 := by
          have hkn : n ≤ k := by
            have hk' : ¬ k < n := by simpa [Finset.mem_range] using hk
            omega
          have hxk : x ∈ K k := hKmono hkn hx
          simp [term, hxk]
        have htsum : φ x = ∑ k ∈ Finset.range n, term k x := by
          change (∑' k, term k x) = _
          exact tsum_eq_sum (s := Finset.range n) hzero
        have hsum_le : (∑ k ∈ Finset.range n, term k x) ≤ n := by
          calc
            (∑ k ∈ Finset.range n, term k x) ≤
                ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by
              apply Finset.sum_le_sum
              intro k hk
              by_cases hxk : x ∈ K k <;> simp [term, hxk]
            _ = n := by simp
        change φ x ≤ (n : ℝ≥0∞)
        rw [htsum]
        exact hsum_le
    have hφSublevel (r : ℝ≥0∞) (hr : r ≠ ∞) :
        IsCompact {x | φ x ≤ r} := by
      obtain ⟨n, hrn⟩ := ENNReal.exists_nat_gt hr
      apply (hKcompact n).of_isClosed_subset (hφLsc.isClosed_preimage r)
      intro x hx
      have hxle : φ x ≤ (n : ℝ≥0∞) := le_trans hx hrn.le
      have hxLevel : x ∈ {x | φ x ≤ (n : ℝ≥0∞)} := by simpa using hxle
      rw [hφLevel n] at hxLevel
      exact hxLevel
    have hIntegral (i : ι) : ∫⁻ x, φ x ∂μ i ≤ 1 := by
      change ∫⁻ x, (∑' n, term n x) ∂μ i ≤ 1
      rw [lintegral_tsum (fun n => (hTermMeas n).aemeasurable)]
      calc
        (∑' n, ∫⁻ x, term n x ∂μ i) = ∑' n, μ i (K n)ᶜ := by
          congr 1
          funext n
          exact lintegral_indicator_one (hKcompact n).isClosed.isOpen_compl.measurableSet
        _ ≤ ∑' n, tightnessError n := ENNReal.tsum_le_tsum fun n => by
          exact (measure_mono (compl_subset_compl.mpr (hK0sub n))).trans (hTail₀ n i)
        _ = 1 := tightnessError_tsum
    exact ⟨φ, hφMeas, hφSublevel, 1, ENNReal.one_ne_top, fun i => hIntegral i⟩
  · rintro ⟨φ, hφMeas, hφSublevel, C, hCtop, hIntegral⟩
    intro ε hε0 hεtop
    let r : ℝ≥0∞ := max 1 (C / ε)
    have hr0 : r ≠ 0 := by
      have h1r : (1 : ℝ≥0∞) ≤ r := le_max_left _ _
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) h1r)
    have hrTop : r ≠ ∞ := by
      have hquot : C / ε < ∞ := ENNReal.div_lt_top hCtop hε0
      have hrlt : r < ∞ := (max_lt_iff).2 ⟨by simp, hquot⟩
      exact hrlt.ne
    have hCr : C ≤ ε * r := by
      calc
        C = (C / ε) * ε := (ENNReal.div_mul_cancel hε0 hεtop).symm
        _ ≤ r * ε := by gcongr; exact le_max_right _ _
        _ = ε * r := mul_comm _ _
    have hMarkov (i : ι) : μ i {x | r ≤ φ x} ≤ ε := by
      calc
        μ i {x | r ≤ φ x} ≤ (∫⁻ x, φ x ∂μ i) / r :=
          MeasureTheory.meas_ge_le_lintegral_div hφMeas.aemeasurable hr0 hrTop
        _ ≤ C / r := ENNReal.div_le_div_right (hIntegral i) r
        _ ≤ ε := (ENNReal.div_le_iff hr0 hrTop).2 hCr
    let K : Set E := {x | φ x ≤ r}
    refine ⟨K, hφSublevel r hrTop, ?_⟩
    intro i
    apply le_trans (measure_mono ?_) (hMarkov i)
    intro x hx
    change ¬ φ x ≤ r at hx
    exact le_of_not_ge hx

end ProSto.Basics
