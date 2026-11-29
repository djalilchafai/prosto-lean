import Mathlib

/-! Analytic change-of-variable preparation for the source Levy density.
The positive inverse-square map has inverse a/sqrt(t), a>0. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def levyInverseRoot (a t : ℝ) : ℝ := a / Real.sqrt t

def levyInverseSquare (a x : ℝ) : ℝ := a^2/x^2

lemma levyInverseRoot_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < levyInverseRoot a t := div_pos ha (Real.sqrt_pos.mpr ht)

lemma levyInverseSquare_pos {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    0 < levyInverseSquare a x := div_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hx)

lemma levyInverseSquare_inverseRoot {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    levyInverseSquare a (levyInverseRoot a t) = t := by
  unfold levyInverseSquare levyInverseRoot
  rw [div_pow, Real.sq_sqrt ht.le]
  field_simp

lemma levyInverseRoot_inverseSquare {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    levyInverseRoot a (levyInverseSquare a x) = x := by
  unfold levyInverseRoot levyInverseSquare
  have hs : Real.sqrt (a^2/x^2) = a/x := by
    rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq hx.le]
  rw [hs]
  field_simp

lemma levyInverseRoot_injOn {a : ℝ} (ha : 0 < a) :
    InjOn (levyInverseRoot a) (Ioi 0) := by
  intro x hx y hy he
  have hh := congrArg (levyInverseSquare a) he
  rw [levyInverseSquare_inverseRoot ha hx, levyInverseSquare_inverseRoot ha hy] at hh
  exact hh

lemma levyInverseRoot_image {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    levyInverseRoot a '' (S ∩ Ioi 0) = {x | 0 < x ∧ levyInverseSquare a x ∈ S} := by
  ext x
  constructor
  · rintro ⟨t, ⟨htS, ht⟩, rfl⟩
    exact ⟨levyInverseRoot_pos ha ht, by rw [levyInverseSquare_inverseRoot ha ht]; exact htS⟩
  · rintro ⟨hx, hS⟩
    exact ⟨levyInverseSquare a x, ⟨hS, levyInverseSquare_pos ha hx.ne'⟩,
      levyInverseRoot_inverseSquare ha hx⟩

lemma levyInverseRoot_hasDerivAt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (levyInverseRoot a) (-a/(2*t*Real.sqrt t)) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hh := (hasDerivAt_const t a).div (Real.hasDerivAt_sqrt ht.ne') hs
  convert hh using 1
  · rfl
  · have hsq := Real.sq_sqrt ht.le
    field_simp
    nlinarith
/-- The positive-branch Jacobian identity, with hypotheses derived from the
actual inverse map. -/
lemma levyInverseRoot_gaussian_change_variables {a : ℝ} (ha : 0 < a)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫⁻ x in {x | 0 < x ∧ levyInverseSquare a x ∈ S}, gaussianPDF 0 1 x) =
      ∫⁻ t in S ∩ Ioi 0, ENNReal.ofReal |(-a/(2*t*Real.sqrt t))| *
        gaussianPDF 0 1 (levyInverseRoot a t) := by
  rw [← levyInverseRoot_image ha S]
  apply lintegral_image_eq_lintegral_abs_deriv_mul (hS.inter measurableSet_Ioi)
  · intro x hx
    exact (levyInverseRoot_hasDerivAt ha hx.2).hasDerivWithinAt
  · exact (levyInverseRoot_injOn ha).mono inter_subset_right

/-- The actual inverse-square Gaussian law: separate positive and negative
branches, use symmetry, and substitute on the positive branch. -/
theorem gaussianInverseSquare_map_apply {a : ℝ} (ha : 0 < a)
    (S : Set ℝ) (hS : MeasurableSet S) :
    ((gaussianReal 0 1).map (levyInverseSquare a)) S =
      2 * ∫⁻ t in S ∩ Ioi 0, ENNReal.ofReal |(-a/(2*t*Real.sqrt t))| *
        gaussianPDF 0 1 (levyInverseRoot a t) := by
  let μ := gaussianReal 0 1
  let E : Set ℝ := {x | 0 < x ∧ levyInverseSquare a x ∈ S}
  have hm : Measurable (levyInverseSquare a) := by unfold levyInverseSquare; fun_prop
  have hE : MeasurableSet E := measurableSet_Ioi.inter (hS.preimage hm)
  have hnegE : MeasurableSet ((fun x : ℝ => -x) ⁻¹' E) := hE.preimage measurable_neg
  have hνneg : μ.map (fun x : ℝ => -x) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have heq : (levyInverseSquare a) ⁻¹' S =ᵐ[μ] E ∪ ((fun x : ℝ => -x) ⁻¹' E) := by
    have h0 : μ {0} = 0 := by
      let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
      exact measure_singleton 0
    have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
      apply ae_iff.mpr
      have he : {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) := by ext x; simp
      rw [he]
      exact h0
    filter_upwards [hne] with x hx
    change (levyInverseSquare a x ∈ S) =
      ((0 < x ∧ levyInverseSquare a x ∈ S) ∨
        (0 < -x ∧ levyInverseSquare a (-x) ∈ S))
    simp only [levyInverseSquare, neg_sq]
    apply propext
    constructor
    · intro h
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · exact Or.inr ⟨neg_pos.mpr hneg, h⟩
      · exact Or.inl ⟨hpos, h⟩
    · rintro (h | h) <;> exact h.2
  have hd : Disjoint E ((fun x : ℝ => -x) ⁻¹' E) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have h1 : 0 < x := hx.1
    have h2 : 0 < -x := hx'.1
    linarith
  have hneg : μ ((fun x : ℝ => -x) ⁻¹' E) = μ E := by
    rw [← Measure.map_apply measurable_neg hE, hνneg]
  have hGaussian : μ E = ∫⁻ x in E, gaussianPDF 0 1 x := by
    rw [show μ = volume.withDensity (gaussianPDF 0 1) from
      gaussianReal_of_var_ne_zero 0 (by norm_num)]
    exact withDensity_apply _ hE
  rw [Measure.map_apply hm hS, measure_congr heq, measure_union hd hnegE, hneg,
    ← two_mul, hGaussian]
  congr 1
  exact levyInverseRoot_gaussian_change_variables ha S hS

def levyJacobianDensity (a : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi 0).indicator (fun t => 2 * (ENNReal.ofReal |(-a/(2*t*Real.sqrt t))| *
    gaussianPDF 0 1 (levyInverseRoot a t)))

lemma measurable_levyJacobianDensity (a : ℝ) : Measurable (levyJacobianDensity a) := by
  unfold levyJacobianDensity levyInverseRoot
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

/-- Actual Gaussian inverse-square distribution as a genuine Lebesgue density,
first in the Jacobian form before simplifying to the printed expression. -/
theorem gaussianInverseSquare_map_eq_jacobianDensity {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).map (levyInverseSquare a) = volume.withDensity (levyJacobianDensity a) := by
  ext S hS
  rw [gaussianInverseSquare_map_apply ha S hS, withDensity_apply _ hS]
  unfold levyJacobianDensity
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [Set.inter_comm (Ioi 0) S, lintegral_const_mul]
  unfold levyInverseRoot
  fun_prop

lemma levyJacobianDensity_formula {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    levyJacobianDensity a t = ENNReal.ofReal
      (a / Real.sqrt (2*Real.pi*t^3) * Real.exp (-(a^2)/(2*t))) := by
  simp only [levyJacobianDensity, Set.indicator, mem_Ioi, ht, ite_true]
  rw [gaussianPDF_def]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  change ENNReal.ofReal (2 : ℝ) * (ENNReal.ofReal |(-a/(2*t*Real.sqrt t))| *
    ENNReal.ofReal (gaussianPDFReal 0 1 (levyInverseRoot a t))) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpi : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hden : Real.sqrt (2*Real.pi*t^3) = Real.sqrt (2*Real.pi)*t*Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      show t^3 = t^2*t by ring, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    ring
  have hexp : -(levyInverseRoot a t)^2 / 2 = -(a^2)/(2*t) := by
    unfold levyInverseRoot
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos (by positivity : 0 < 2*t*Real.sqrt t)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hexp]
  rw [hden]
  field_simp

/-- The source real-valued Levy density, zero outside strictly positive time. -/
def brownianLevyDensityReal (a t : ℝ) : ℝ :=
  if 0 < t then |a| / Real.sqrt (2*Real.pi*t^3) * Real.exp (-(a^2)/(2*t)) else 0

def brownianLevyDensity (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (brownianLevyDensityReal a t)

lemma brownianLevyDensityReal_nonneg (a t : ℝ) : 0 ≤ brownianLevyDensityReal a t := by
  unfold brownianLevyDensityReal
  split_ifs <;> positivity

lemma measurable_brownianLevyDensity (a : ℝ) : Measurable (brownianLevyDensity a) := by
  unfold brownianLevyDensity brownianLevyDensityReal
  apply ENNReal.measurable_ofReal.comp
  exact (show Measurable (fun t : ℝ => |a| / Real.sqrt (2*Real.pi*t^3) *
    Real.exp (-(a^2)/(2*t))) by fun_prop).ite measurableSet_Ioi measurable_const

/-- The Gaussian inverse-square law has exactly the source density, for all
nonzero real a. No density premise or assumed normalization is used. -/
theorem gaussianInverseSquare_map_eq_levyDensity {a : ℝ} (ha : a ≠ 0) :
    (gaussianReal 0 1).map (levyInverseSquare a) = volume.withDensity (brownianLevyDensity a) := by
  have he : levyInverseSquare a = levyInverseSquare |a| := by
    funext x
    simp only [levyInverseSquare, sq_abs]
  rw [he, gaussianInverseSquare_map_eq_jacobianDensity (abs_pos.mpr ha)]
  congr 1
  funext t
  by_cases ht : 0 < t
  · rw [levyJacobianDensity_formula (abs_pos.mpr ha) ht]
    simp only [brownianLevyDensity, brownianLevyDensityReal, ite_eq_left ht, sq_abs]
  · simp only [levyJacobianDensity, Set.indicator, mem_Ioi, ht, ite_false,
      brownianLevyDensity, brownianLevyDensityReal, ENNReal.ofReal_zero]

/-- Normalization is a consequence of the actual Gaussian pushforward. -/
theorem brownianLevyDensity_lintegral {a : ℝ} (ha : a ≠ 0) :
    (∫⁻ t, brownianLevyDensity a t) = 1 := by
  have hh := congrArg (fun μ : Measure ℝ => μ univ) (gaussianInverseSquare_map_eq_levyDensity ha)
  have hm : Measurable (levyInverseSquare a) := by unfold levyInverseSquare; fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hh
  exact hh.symm

end ProSto.Brownian
