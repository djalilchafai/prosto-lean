import ProSto.Basics.StableDomainOfAttractionTailHypotheses
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A derived dyadic Potter estimate for actual regularly varying tails.
The growth constant is strictly below four because alpha is below two;
this is the input for small-jump second-moment control. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainAbsoluteTail_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (stableDomainAbsoluteTail μ) := by
  intro x y hxy
  apply measureReal_mono (μ := μ) ?_ (measure_ne_top _ _)
  intro z hz
  exact lt_of_le_of_lt hxy hz

def stableDomainDyadicTailConstant (α : ℝ) : ℝ := ((2 : ℝ)^α+4)/2

theorem stableDomainDyadicTailConstant_bounds {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    1 < stableDomainDyadicTailConstant α ∧ stableDomainDyadicTailConstant α < 4 := by
  have hl : (1 : ℝ) < (2 : ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  have hu : (2 : ℝ)^α < 4 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα2
    norm_num [Real.rpow_two] at hh ⊢
    exact hh
  unfold stableDomainDyadicTailConstant
  constructor <;> linarith

theorem stableDomain_dyadic_tail_step (μ : Measure ℝ) {α p : ℝ}
    (h : StableDomainOfAttractionTails μ α p) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x →
      0 < stableDomainAbsoluteTail μ x ∧
      stableDomainAbsoluteTail μ (x/2) ≤
        stableDomainDyadicTailConstant α*stableDomainAbsoluteTail μ x := by
  have he : ((1/2 : ℝ)^(-α)) = (2 : ℝ)^α := by
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hc : (2 : ℝ)^α < stableDomainDyadicTailConstant α := by
    have hu := (stableDomainDyadicTailConstant_bounds h.alpha_pos h.alpha_lt_two).2
    unfold stableDomainDyadicTailConstant at *
    linarith
  have hh := (h.regular_variation (1/2) (by norm_num)).eventually (eventually_lt_nhds (he.symm ▸ hc))
  have hh' : ∀ᶠ x : ℝ in atTop,
      0 < stableDomainAbsoluteTail μ x ∧
      stableDomainAbsoluteTail μ (x/2) ≤
        stableDomainDyadicTailConstant α*stableDomainAbsoluteTail μ x := by
    filter_upwards [hh,h.absolute_tail_pos] with x hx hpos
    refine ⟨hpos,?_⟩
    have hx' := (div_lt_iff₀ hpos).mp hx
    convert hx'.le using 1 <;> congr 1 <;> ring
  obtain ⟨R,hR⟩ := eventually_atTop.mp hh'
  exact ⟨max 1 R,le_max_left _ _,fun x hx => hR x ((le_max_right _ _).trans hx)⟩

theorem stableDomain_dyadic_tail_iterate (μ : Measure ℝ) (R c : ℝ)
    (hR : 0 < R) (hc : 0 ≤ c)
    (hstep : ∀ y : ℝ, R ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) (x : ℝ) (k : ℕ)
    (hx : R ≤ x/(2 : ℝ)^k) :
    stableDomainAbsoluteTail μ (x/(2 : ℝ)^k) ≤ c^k*stableDomainAbsoluteTail μ x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hx0 : 0 ≤ x := by
        have hh : 0 < x/(2 : ℝ)^(k+1) := hR.trans_le hx
        have hd : 0 < (2 : ℝ)^(k+1) := by positivity
        exact ((div_pos_iff.mp hh).resolve_right (by rintro ⟨_,hn⟩; linarith)).1.le
      have hden : (2 : ℝ)^k ≤ (2 : ℝ)^(k+1) := by
        rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hsmall : x/(2 : ℝ)^(k+1) ≤ x/(2 : ℝ)^k :=
        div_le_div_of_nonneg_left hx0 (by positivity) hden
      have hbase := ih (hx.trans hsmall)
      have hs := hstep (x/(2 : ℝ)^k) (hx.trans hsmall)
      have he : (x/(2 : ℝ)^k)/2 = x/(2 : ℝ)^(k+1) := by
        rw [pow_succ,div_div]
      rw [he] at hs
      apply hs.trans
      calc
        c*stableDomainAbsoluteTail μ (x/(2 : ℝ)^k) ≤
            c*(c^k*stableDomainAbsoluteTail μ x) := mul_le_mul_of_nonneg_left hbase hc
        _ = c^(k+1)*stableDomainAbsoluteTail μ x := by rw [pow_succ]; ring

end ProSto.Basics
