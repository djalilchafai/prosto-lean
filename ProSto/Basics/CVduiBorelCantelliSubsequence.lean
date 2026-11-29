import Mathlib
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Borel–Cantelli subsequence in the proof of `cvdui`

Source: `ch-rappels.tex`, proof of `cvdui`, lines 925–928. From convergence
in probability, choose a strictly increasing subsequence for which the
probabilities of the events
`{|X_(φ k) - X| ≥ 1/(k+1)}` are bounded by a summable geometric sequence.
The first Borel–Cantelli lemma then gives almost-sure convergence of this
subsequence to `X`. The subsequent Fatou estimate is formalized separately.
-/

open MeasureTheory Filter
open Topology
open scoped ENNReal

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def bcError (k : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)

private theorem bcError_pos (k : ℕ) : 0 < bcError k := by
  unfold bcError
  rw [pos_iff_ne_zero]
  exact pow_ne_zero _ (by norm_num)

private theorem bcError_sum : (∑' k, bcError k) = 1 := by
  simp_rw [bcError]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Choose a threshold index at which the `k`th error event has probability
at most the `k`th geometric tolerance. -/
private noncomputable def bcRawIndex
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0))
    (k : ℕ) : ℕ :=
  Classical.choose <| (ENNReal.tendsto_atTop_zero.mp
    (hprob (1 / (k + 1 : ℕ)) (by positivity))) (bcError k) (bcError_pos k)

private theorem bcRawIndex_spec
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0))
    (k : ℕ) :
    ∀ n, bcRawIndex μ Xn X hprob k ≤ n →
      μ {ω | (1 / (k + 1 : ℕ) : ℝ) ≤ |Xn n ω - X ω|} ≤ bcError k := by
  have hs := Classical.choose_spec <| (ENNReal.tendsto_atTop_zero.mp
    (hprob (1 / (k + 1 : ℕ)) (by positivity))) (bcError k) (bcError_pos k)
  simpa [bcRawIndex] using hs

/-- The chosen indices are made strictly increasing while preserving the
tail estimate at each index. -/
private noncomputable def bcIndex
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) : ℕ → ℕ :=
  Nat.rec (bcRawIndex μ Xn X hprob 0)
    (fun k prev => max (bcRawIndex μ Xn X hprob (k + 1)) (prev + 1))

private theorem bcIndex_ge_raw
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0))
    (k : ℕ) : bcRawIndex μ Xn X hprob k ≤ bcIndex μ Xn X hprob k := by
  cases k with
  | zero => simp [bcIndex]
  | succ k => simp [bcIndex]

private theorem bcIndex_strictMono
    (μ : Measure Ω) (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    StrictMono (bcIndex μ Xn X hprob) := by
  exact strictMono_nat_of_lt_succ fun k => by
    simp [bcIndex]

/-- Convergence in probability admits an almost-surely convergent subsequence.
The proof chooses summable error probabilities and applies the first
Borel–Cantelli lemma, as in the course's proof of `cvdui`. -/
theorem exists_strictMono_subsequence_tendsto_ae_of_tendsto_probability
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k => Xn (φ k) ω) atTop (𝓝 (X ω)) := by
  let φ := bcIndex μ Xn X hprob
  have hφstrict : StrictMono φ := bcIndex_strictMono μ Xn X hprob
  let E : ℕ → Set Ω := fun k =>
    {ω | (1 / (k + 1 : ℕ) : ℝ) ≤ |Xn (φ k) ω - X ω|}
  have hbound : ∀ k, μ (E k) ≤ bcError k := by
    intro k
    dsimp [E, φ]
    apply bcRawIndex_spec μ Xn X hprob k
    exact le_trans (bcIndex_ge_raw μ Xn X hprob k) (le_rfl)
  have hsum : (∑' k, μ (E k)) ≤ 1 := by
    calc
      (∑' k, μ (E k)) ≤ ∑' k, bcError k := ENNReal.tsum_le_tsum hbound
      _ = 1 := bcError_sum
  have hsum_ne_top : (∑' k, μ (E k)) ≠ ∞ := ne_of_lt (hsum.trans_lt (by simp))
  have hfinite : ∀ᵐ ω ∂μ, {k | ω ∈ E k}.Finite :=
    ae_finite_setOfPred_mem hsum_ne_top
  have hthreshold : Tendsto
      (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsucc : Tendsto (fun k : ℕ => k + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b, ?_⟩
      intro k hk
      omega
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hsucc
  refine ⟨φ, hφstrict, ?_⟩
  filter_upwards [hfinite] with ω hω
  have heventually_not : ∀ᶠ k in atTop, ω ∉ E k := by
    have hcofinite := hω.eventually_cofinite_notMem
    simpa only [Nat.cofinite_eq_atTop, Set.mem_ofPred_eq] using hcofinite
  have happrox : ∀ᶠ k in atTop,
      |Xn (φ k) ω - X ω| < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    filter_upwards [heventually_not] with k hk
    have hnot : ¬ (1 / (k + 1 : ℕ) : ℝ) ≤ |Xn (φ k) ω - X ω| := by
      exact fun hle => hk hle
    exact lt_of_not_ge hnot
  have hdiff : Tendsto (fun k => Xn (φ k) ω - X ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have heventually := happrox.and (hthreshold.eventually (Iio_mem_nhds hε))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 heventually
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨hk, hsmall⟩ := hK k hk
    rw [Real.dist_eq]
    simpa using hk.trans hsmall
  have hadd := hdiff.add_const (X ω)
  have heq : (fun k => Xn (φ k) ω) = fun k => (Xn (φ k) ω - X ω) + X ω := by
    funext k
    ring
  rw [heq]
  simpa using hadd

end ProSto.Basics
