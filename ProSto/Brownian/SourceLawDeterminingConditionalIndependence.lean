import ProSto.Brownian.BmFourierLaplaceSourceEventTests
import Mathlib.Probability.Independence.Integration
import ProSto.Brownian.BmFourierLaplaceVectorUniqueness
import ProSto.Brownian.BmFourierLaplaceMgfUniqueness

/-! The conditional-independence argument with a law-determining family
of test functions in the French Brownian chapter, lines 376–383. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Brownian

variable {Ω S I V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- The tests distinguish any two probability laws under which they are integrable. -/
def DeterminesProbabilityLaws (f : I → S → V) : Prop :=
  ∀ μ ν : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    (∀ i, Integrable (f i) μ) → (∀ i, Integrable (f i) ν) →
    (∀ i, ∫ x, f i x ∂μ = ∫ x, f i x ∂ν) → μ = ν

/-- Independence from a sub-sigma-algebra is equivalent to the conditional
expectations of a law-determining family being almost surely constant. -/
theorem independent_iff_constant_law_determining_tests
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X : Ω → S) (hX : Measurable[mΩ] X) (f : I → S → V) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (f i ∘ X) P) (hd : DeterminesProbabilityLaws f) :
    Indep (MeasurableSpace.comap X inferInstance) m P ↔
      ∀ i, ∃ c : V, P[f i ∘ X | m] =ᵐ[P] fun _ => c := by
  let : MeasurableSpace Ω := mΩ
  constructor
  · intro hi i
    exact ⟨_, condExp_indep_eq hX.comap_le hm
      ((hf i).comp (comap_measurable X)).stronglyMeasurable hi⟩
  · intro hconst
    have hmean (i : I) : P[f i ∘ X | m] =ᵐ[P] fun _ => ∫ ω, f i (X ω) ∂P := by
      obtain ⟨c, hc⟩ := hconst i
      have he : (∫ ω, f i (X ω) ∂P) = c := calc
        _ = ∫ ω, P[f i ∘ X | m] ω ∂P := (integral_condExp hm).symm
        _ = ∫ _ : Ω, c ∂P := integral_congr_ae hc
        _ = c := by simp
      simpa only [he] using hc
    apply (source_law_independent_of_restricted_images P m X hX (P.map X) ?_).2
    intro A hA
    by_cases hzero : P A = 0
    · rw [Measure.restrict_eq_zero.mpr hzero, Measure.map_zero, hzero, zero_smul]
    let Q := ProbabilityTheory.cond P A
    let : IsProbabilityMeasure Q := cond_isProbabilityMeasure hzero
    have hQ : Q.map X = P.map X := by
      apply hd
      · exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
      · exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
      · intro i
        apply (integrable_map_measure (hf i).aestronglyMeasurable hX.aemeasurable).mpr
        exact (hint i).restrict.smul_measure (ENNReal.inv_ne_top.mpr hzero)
      · intro i
        exact (integrable_map_measure (hf i).aestronglyMeasurable hX.aemeasurable).mpr (hint i)
      · intro i
        rw [integral_map hX.aemeasurable (hf i).aestronglyMeasurable,
          integral_map hX.aemeasurable (hf i).aestronglyMeasurable]
        change (∫ ω, f i (X ω) ∂((P A)⁻¹ • P.restrict A)) = ∫ ω, f i (X ω) ∂P
        have he := source_conditional_constant_setIntegral P m hm (f i ∘ X)
          (hint i) _ (hmean i) A hA
        rw [integral_smul_measure]
        change (P A)⁻¹.toReal • (∫ ω in A, (f i ∘ X) ω ∂P) = _
        rw [he, ENNReal.toReal_inv, Measure.real_def, smul_smul,
          inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hzero, measure_ne_top P A⟩), one_smul]
    have he := congrArg (fun μ : Measure S => P A • μ) hQ
    change P A • (((P A)⁻¹ • P.restrict A).map X) = _ at he
    rwa [Measure.map_smul _ hX.aemeasurable.restrict, smul_smul,
      ENNReal.mul_inv_cancel hzero (measure_ne_top P A), one_smul] at he

/-- After conditioning, the expectation against a bounded past variable factors
for every measurable test whose value on X is integrable. -/
theorem law_determining_tests_integrable_past_factorization
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X : Ω → S) (hX : Measurable[mΩ] X) (f : I → S → V) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (f i ∘ X) P) (hd : DeterminesProbabilityLaws f)
    (hconst : ∀ i, ∃ c : V, P[f i ∘ X | m] =ᵐ[P] fun _ => c)
    (g : S → W) (hg : Measurable g) (hgInt : Integrable (g ∘ X) P)
    (Z : Ω → ℝ) (hZ : Measurable[m] Z) {D : ℝ} (hZBound : ∀ ω, ‖Z ω‖ ≤ D) :
    (P[g ∘ X | m] =ᵐ[P] fun _ => ∫ ω, g (X ω) ∂P) ∧
    Integrable (fun ω => Z ω • g (X ω)) P ∧
    (∫ ω, Z ω • g (X ω) ∂P) = (∫ ω, Z ω • P[g ∘ X | m] ω ∂P) ∧
    (∫ ω, Z ω • P[g ∘ X | m] ω ∂P) = (∫ ω, Z ω ∂P) • ∫ ω, g (X ω) ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hi := (independent_iff_constant_law_determining_tests P m hm X hX f hf hint hd).mpr hconst
  have hgX := hg.comp (comap_measurable X)
  have hCE := condExp_indep_eq hX.comap_le hm hgX.stronglyMeasurable hi
  have hZ' := hZ.mono hm le_rfl
  have hiZ : IndepFun Z (g ∘ X) P := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left hi.symm hZ.comap_le) hgX.comap_le)
  have hprod : Integrable (fun ω => Z ω • g (X ω)) P :=
    hgInt.bdd_smul D hZ'.aestronglyMeasurable (Filter.Eventually.of_forall hZBound)
  have hFactor := hiZ.integral_fun_smul_eq_smul_integral hZ'.aestronglyMeasurable
    (hg.comp hX).aestronglyMeasurable
  have hCondFactor : (∫ ω, Z ω • P[g ∘ X | m] ω ∂P) =
      (∫ ω, Z ω ∂P) • ∫ ω, g (X ω) ∂P := by
    calc
      _ = ∫ ω, Z ω • (∫ x, g (X x) ∂P) ∂P := by
        apply integral_congr_ae
        filter_upwards [hCE] with ω hω
        exact congrArg (Z ω • ·) hω
      _ = _ := by rw [integral_smul_const]
  exact ⟨hCE, hprod, hFactor.trans hCondFactor.symm, hCondFactor⟩

/-- The determining tests imply the full bounded-test formula. For every
bounded measurable g and bounded past variable Z, both the integral of
Z • g(X) and that of Z times its conditional expectation factor. -/
theorem law_determining_tests_bounded_past_factorization
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (X : Ω → S) (hX : Measurable[mΩ] X) (f : I → S → V) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (f i ∘ X) P) (hd : DeterminesProbabilityLaws f)
    (hconst : ∀ i, ∃ c : V, P[f i ∘ X | m] =ᵐ[P] fun _ => c)
    (g : S → W) (hg : Measurable g) {C : ℝ} (hgBound : ∀ x, ‖g x‖ ≤ C)
    (Z : Ω → ℝ) (hZ : Measurable[m] Z) {D : ℝ} (hZBound : ∀ ω, ‖Z ω‖ ≤ D) :
    (P[g ∘ X | m] =ᵐ[P] fun _ => ∫ ω, g (X ω) ∂P) ∧
    Integrable (fun ω => Z ω • g (X ω)) P ∧
    (∫ ω, Z ω • g (X ω) ∂P) = (∫ ω, Z ω • P[g ∘ X | m] ω ∂P) ∧
    (∫ ω, Z ω • P[g ∘ X | m] ω ∂P) = (∫ ω, Z ω ∂P) • ∫ ω, g (X ω) ∂P := by
  let : MeasurableSpace Ω := mΩ
  apply law_determining_tests_integrable_past_factorization
    P m hm X hX f hf hint hd hconst g hg _ Z hZ hZBound
  exact Integrable.mono' (integrable_const C) (hg.comp hX).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => hgBound (X ω))

/-- All Fourier frequencies distinguish probability laws on a finite real vector space. -/
theorem vector_fourier_tests_determine_probability_laws (d : ℕ) :
    DeterminesProbabilityLaws (fun freq (x : Fin d → ℝ) =>
      Complex.exp ((sourceBrownianDot freq x : ℂ) * Complex.I)) := by
  intro μ ν hμ hν _ _ he
  let : IsProbabilityMeasure μ := hμ
  let : IsProbabilityMeasure ν := hν
  apply Measure.ext_of_charFunDual
  funext L
  let freq : Fin d → ℝ := fun i => L (Pi.single i 1)
  have hL : sourceBrownianDot freq = L := funext (sourceBrownianDot_dual L)
  simpa only [charFunDual_apply, ← hL] using he freq

/-- The Laplace tests also distinguish finite-dimensional probability laws
when their exponential moments exist at every frequency. -/
theorem vector_laplace_tests_determine_probability_laws (d : ℕ) :
    DeterminesProbabilityLaws (fun freq (x : Fin d → ℝ) =>
      Real.exp (sourceBrownianDot freq x)) := by
  intro μ ν hμ hν hiμ _ he
  let : IsProbabilityMeasure μ := hμ
  let : IsProbabilityMeasure ν := hν
  apply source_vector_law_eq_of_dot_laws
  intro freq
  have hdot : Measurable (sourceBrownianDot freq) := by unfold sourceBrownianDot; fun_prop
  let : IsProbabilityMeasure (ν.map (sourceBrownianDot freq)) :=
    (Measure.isProbabilityMeasure_map_iff hdot.aemeasurable).mpr hν
  apply source_law_eq_of_mgf μ _ hdot.aemeasurable
  · have hall : integrableExpSet (sourceBrownianDot freq) μ = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro u
      change Integrable (fun x => Real.exp (u * sourceBrownianDot freq x)) μ
      simpa only [sourceBrownianDot_scale] using hiμ (fun i => u * freq i)
    rw [hall]
    simp
  · funext u
    change (∫ x, Real.exp (u * sourceBrownianDot freq x) ∂μ) =
      ∫ y, Real.exp (u * y) ∂ν.map (sourceBrownianDot freq)
    rw [integral_map hdot.aemeasurable (by fun_prop)]
    simpa only [sourceBrownianDot_scale] using he (fun i => u * freq i)

end ProSto.Brownian
