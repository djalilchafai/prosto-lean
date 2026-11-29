import ProSto.Basics.StableUniversalityIidSmallSum
import ProSto.Basics.StableUniversalityLacunarySmallVarianceRate

/-! Derived Chebyshev control of actual small-atom sums. No remainder bound is
an input to the iid counterexample. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_markov_abs_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : MemLp Y 2 P)
    (r : ℝ) (hr : 0<r) :
    P.real {ω | r < |Y ω|}≤(∫ ω, (Y ω)^2 ∂P)/r^2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => sq_nonneg (Y ω))) hY.integrable_sq (r^2)
  have hs : {ω | r < |Y ω|}⊆{ω | r^2≤(Y ω)^2} := by
    intro ω hω
    change r < |Y ω| at hω
    change r^2≤(Y ω)^2
    nlinarith [sq_abs (Y ω),abs_nonneg (Y ω)]
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  nlinarith

lemma stableUniversalitySmallSum_bad_probability_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P) :
    Tendsto (fun k : ℕ => P.real {ω | stableUniversalityAtom (k+1)/((k : ℝ)+1)<
      |stableUniversalitySmallSum X (k+1) (stableUniversalitySampleSize (k+1)) ω|}) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ stableUniversalitySmall_chebyshev_rate
  apply Eventually.of_forall
  intro k
  have hr : 0<stableUniversalityAtom (k+1)/((k : ℝ)+1) := div_pos (stableUniversalityAtom_pos _) (by positivity)
  have h := stableUniversality_markov_abs_sq P _
    (stableUniversalitySmallSum_memLp P X hl (k+1) (stableUniversalitySampleSize (k+1))) _ hr
  rw [stableUniversalitySmallSum_second P X hi hl] at h
  apply h.trans_eq
  field_simp
  <;> ring

end ProSto.Basics
