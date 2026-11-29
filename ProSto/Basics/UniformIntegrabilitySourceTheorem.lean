import ProSto.Basics.CVduiSourceTheorem
import ProSto.Basics.UIValleePoussinAssembly

/-! The three real-family criteria and the additional convex potential in
`ui`, ch-rappels.tex:670–893. The potential in criterion(iii) need not be
monotone; monotonicity is a conclusion of the explicit source construction. -/

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace ProSto.Basics

theorem quantitative_superlinear_iff_ratio_tendsto (φ : NNReal → NNReal) :
    (∀ c : NNReal, 0 < c → ∃ R : NNReal, ∀ x, R ≤ x → x ≤ c * φ x) ↔
      Tendsto (fun x => φ x / x) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro b
    obtain ⟨R, hR⟩ := h (1 / (b + 1)) (by positivity)
    apply eventually_atTop.2
    refine ⟨max R 1, ?_⟩
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hx)
    apply (le_div_iff₀ hxpos).mpr
    have hh := hR x ((le_max_left R 1).trans hx)
    have hh' : x ≤ φ x / (b + 1) := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
    have hm := (le_div_iff₀ (show (0 : NNReal) < b + 1 by positivity)).mp hh'
    nlinarith
  · intro h c hc
    obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_atTop.1 h (1 / c))
    refine ⟨R, ?_⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < x := pos_iff_ne_zero.mpr hx0
    have hm := (le_div_iff₀ hxpos).mp (hR x hx)
    calc
      x = c * ((1 / c) * x) := by field_simp
      _ ≤ c * φ x := mul_le_mul_of_nonneg_left hm hc.le

/-- The unconstrained measurable potential criterion in the printed statement. -/
def HasSourceValleePoussinPotential
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : ι → Ω → NNReal) : Prop :=
  ∃ φ : NNReal → NNReal, Measurable φ ∧
    Tendsto (fun x => φ x / x) atTop atTop ∧
      ∃ C : ENNReal, C < ∞ ∧ ∀ i, ∫⁻ ω, (φ (Z i ω) : ENNReal) ∂μ ≤ C

/-- Superlinearity controls tails without a monotonicity assumption on φ. -/
theorem source_potential_implies_tails
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → NNReal} (hZ : ∀ i, Measurable (Z i))
    (h : HasSourceValleePoussinPotential μ Z) : IsUniformlyIntegrable μ Z := by
  classical
  obtain ⟨φ, hφ, hRatio, C, hC, hMoment⟩ := h
  have hSuper := (quantitative_superlinear_iff_ratio_tendsto φ).mpr hRatio
  intro ε hε
  let c : NNReal := ε / (C.toNNReal + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR⟩ := hSuper c hc
  refine ⟨R, ?_⟩
  intro i
  calc
    uiTail μ (Z i) R ≤ ∫⁻ ω, (c * φ (Z i ω) : ENNReal) ∂μ := by
      unfold uiTail
      apply lintegral_mono
      intro ω
      by_cases hω : R ≤ Z i ω
      · simpa [hω] using ENNReal.coe_le_coe.mpr (hR (Z i ω) hω)
      · simp [hω]
    _ = (c : ENNReal) * ∫⁻ ω, (φ (Z i ω) : ENNReal) ∂μ :=
      lintegral_const_mul _ ((hφ.comp (hZ i)).coe_nnreal_ennreal)
    _ ≤ (c : ENNReal) * C := by
      gcongr
      exact hMoment i
    _ ≤ ε := by
      rw [← ENNReal.coe_toNNReal hC.ne]
      apply ENNReal.coe_le_coe.mpr
      dsimp [c]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : (0 : NNReal) < C.toNNReal + 1)).mpr
      nlinarith

/-- All three source criteria for a real-valued family, plus a single explicit
potential satisfying all the additional source properties. -/
theorem uniformIntegrability_source_criteria
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    let Z := fun i ω => ‖X i ω‖₊
    (IsUniformlyIntegrable μ Z ↔ HasUniformAbsoluteContinuity μ Z) ∧
    (IsUniformlyIntegrable μ Z ↔ HasSourceValleePoussinPotential μ Z) ∧
    (IsUniformlyIntegrable μ Z → ∃ φ : NNReal → NNReal,
      Measurable φ ∧ Monotone φ ∧ UIValleePoussinConstruction.ConvexNNReal φ ∧
      (∀ x, φ x ≤ x * x) ∧ Tendsto (fun x => φ x / x) atTop atTop ∧
      ∀ i, ∫⁻ ω, (φ (Z i ω) : ENNReal) ∂μ ≤ 1) := by
  let Z := fun i ω => ‖X i ω‖₊
  have hZ (i : ι) : Measurable (Z i) := measurable_nnnorm.comp (hX i)
  have hConstruct (h : IsUniformlyIntegrable μ Z) : ∃ φ : NNReal → NNReal,
      Measurable φ ∧ Monotone φ ∧ UIValleePoussinConstruction.ConvexNNReal φ ∧
      (∀ x, φ x ≤ x * x) ∧ Tendsto (fun x => φ x / x) atTop atTop ∧
      ∀ i, ∫⁻ ω, (φ (Z i ω) : ENNReal) ∂μ ≤ 1 := by
    let τ := UIValleePoussinConstruction.threshold μ Z h
    let φ := UIValleePoussinConstruction.sourcePotentialNN τ
    have hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n :=
      UIValleePoussinConstruction.threshold_ge_index μ Z h
    refine ⟨φ, UIValleePoussinConstruction.sourcePotentialNN_measurable τ,
      UIValleePoussinConstruction.sourcePotentialNN_monotone τ hτ,
      UIValleePoussinConstruction.sourcePotentialNN_convex τ hτ,
      UIValleePoussinConstruction.sourcePotentialNN_le_sq τ hτ, ?_, ?_⟩
    · exact (quantitative_superlinear_iff_ratio_tendsto φ).mp
        (UIValleePoussinConstruction.sourcePotentialNN_superlinear τ hτ)
    · intro i
      have hb := UIValleePoussinConstruction.sourcePotential_integral_le_one hZ h i
      simpa only [φ, ← UIValleePoussinConstruction.sourcePotential_eq_coe_nnreal τ hτ] using hb
  refine ⟨(uniformAbsoluteContinuity_iff_source_tails μ Z hZ).symm, ?_, hConstruct⟩
  constructor
  · intro h
    obtain ⟨φ, hm, _, _, _, hs, hi⟩ := hConstruct h
    exact ⟨φ, hm, hs, 1, ENNReal.one_lt_top, hi⟩
  · exact source_potential_implies_tails hZ

end ProSto.Basics
