import ProSto.Basics.StableLevyOriginalRareIndicators
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The actual original large-jump count has its binomial mean and a
Markov tail bound. Empty prefixes and event probabilities zero or one
are retained; no jump-count tightness is supplied as a premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginalRareCount_real_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n M : ℕ) :
    HasLaw (fun ω => (stableLevyOriginalRareCount X a ε n M ω : ℝ))
      Bin(ℝ,M,stableLevyRareJumpProbability μ a ε n) P := by
  have hc := stableLevyOriginalRareCount_hasLaw P X hm μ hi hl a ε n M
  have hh : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ,M,stableLevyRareJumpProbability μ a ε n)
      Bin(M,stableLevyRareJumpProbability μ a ε n) := ⟨(measurable_of_countable _).aemeasurable,rfl⟩
  exact hh.fun_comp hc

theorem stableLevyOriginalRareCount_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n M : ℕ) :
    (∫ ω,(stableLevyOriginalRareCount X a ε n M ω : ℝ) ∂P) =
      (stableLevyRareJumpProbability μ a ε n : ℝ)*(M : ℝ) :=
  integral_of_hasLaw_binomial (stableLevyOriginalRareCount_real_hasLaw P X hm μ hi hl a ε n M)

theorem stableLevyOriginalRareCount_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n M K : ℕ) (hK : 0 < K) :
    P {ω | K < stableLevyOriginalRareCount X a ε n M ω} ≤
      ENNReal.ofReal ((stableLevyRareJumpProbability μ a ε n : ℝ)*(M : ℝ)/(K : ℝ)) := by
  let N := fun ω => (stableLevyOriginalRareCount X a ε n M ω : ℝ)
  have hNm : Measurable N := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (stableLevyOriginalRareCount_measurable X hm a ε n M)
  have hNi : Integrable N P :=
    (stableLevyOriginalRareCount_real_hasLaw P X hm μ hi hl a ε n M).integrable_comp
      (integrable_map_cast_binomial (id : ℝ → ℝ))
  have hsub : {ω | K < stableLevyOriginalRareCount X a ε n M ω} ⊆
      {ω | ENNReal.ofReal (K : ℝ) ≤ ENNReal.ofReal (N ω)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    change K < stableLevyOriginalRareCount X a ε n M ω at hω
    change (K : ℝ) ≤ (stableLevyOriginalRareCount X a ε n M ω : ℝ)
    exact_mod_cast hω.le
  apply (measure_mono hsub).trans
  have hh := meas_ge_le_lintegral_div (μ := P) (ENNReal.measurable_ofReal.comp hNm).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < K from Nat.cast_pos.mpr hK))) ENNReal.ofReal_ne_top
  apply hh.trans_eq
  change (∫⁻ ω,ENNReal.ofReal (N ω) ∂P)/ENNReal.ofReal (K : ℝ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hNi (Eventually.of_forall (fun _ => Nat.cast_nonneg _)),
    show (∫ ω,N ω ∂P) = _ from stableLevyOriginalRareCount_mean P X hm μ hi hl a ε n M,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < K from Nat.cast_pos.mpr hK)]

end ProSto.Basics
