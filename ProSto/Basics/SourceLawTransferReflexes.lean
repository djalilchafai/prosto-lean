import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! ch-rappels.tex lines 77–105: independence as product joint law, the
transfer (transport) formula for the law of a variable on an arbitrary
measurable target, the default real Borel convention, and the basic reflexes
(probabilities as indicator expectations, counting with indicators, the
partition `1 = 1_A + 1_{Aᶜ}`, Fubini–Tonelli exchanges). All statements are on
the original probability space and use the actual law `P.map X`. -/
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

/-! ### L77–78: independence iff product structure of the joint law -/

/-- Two variables with arbitrary measurable targets. -/
theorem source_indep_pair_iff_product_joint_law {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IndepFun X Y P ↔ P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX hY

/-- Finite family: the joint law is the finite product of the marginal laws. -/
theorem source_indep_finite_family_iff_product_joint_law {Ω ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (i : ι) → Ω → E i)
    (hX : ∀ i, AEMeasurable (X i) P) :
    iIndepFun X P ↔ P.map (fun ω i => X i ω) = Measure.pi (fun i => P.map (X i)) :=
  iIndepFun_iff_map_fun_eq_pi_map hX

/-- Arbitrary (possibly uncountable) family of measurable variables: the joint
law on the product space is the infinite product of the marginal laws. -/
theorem source_indep_family_iff_product_joint_law {Ω ι : Type*} [MeasurableSpace Ω]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (i : ι) → Ω → E i) (hX : ∀ i, Measurable (X i)) :
    iIndepFun X P ↔ P.map (fun ω i => X i ω) = Measure.infinitePi (fun i => P.map (X i)) :=
  iIndepFun_iff_map_fun_eq_infinitePi_map hX

/-- Source endpoint for L77–78 (pair and arbitrary families). -/
theorem source_independence_iff_product_joint_law {Ω ι : Type*} [MeasurableSpace Ω]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (i : ι) → Ω → E i) (hX : ∀ i, Measurable (X i)) :
    (iIndepFun X P ↔ P.map (fun ω i => X i ω) = Measure.infinitePi (fun i => P.map (X i))) ∧
    (∀ i j, IndepFun (X i) (X j) P ↔
      P.map (fun ω => (X i ω, X j ω)) = (P.map (X i)).prod (P.map (X j))) :=
  ⟨source_indep_family_iff_product_joint_law P X hX, fun i j =>
    source_indep_pair_iff_product_joint_law P (X i) (X j) (hX i).aemeasurable
      (hX j).aemeasurable⟩

/-! ### L80–93: transfer formula -/

/-- The law of `X` (image measure of `P` by `X`) is a probability law on `E`. -/
theorem source_law_is_probability {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) ∧ HasLaw X (P.map X) P :=
  ⟨inferInstance, ⟨hX.aemeasurable, rfl⟩⟩

/-- Nonnegative (extended-valued) `h`: no integrability needed. -/
theorem source_transfer_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (h : E → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ ω, h (X ω) ∂P = ∫⁻ x, h x ∂(P.map X) :=
  (lintegral_map hh hX).symm

/-- Real-valued measurable `h`, as in the source; for `h ≥ 0` the left side is
`𝔼(h(X)) ∈ [0,∞]`. The Bochner identity needs no integrability hypothesis. -/
theorem source_transfer_real_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (h : E → ℝ) (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal (h (X ω)) ∂P = ∫⁻ x, ENNReal.ofReal (h x) ∂(P.map X) ∧
      ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X) :=
  ⟨source_transfer_nonneg P X hX _ (ENNReal.measurable_ofReal.comp hh),
    (integral_map hX.aemeasurable hh.aestronglyMeasurable).symm⟩

/-- Bounded measurable `h`: both sides are genuinely integrable and equal. -/
theorem source_transfer_bounded {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (h : E → ℝ) (hh : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    Integrable (fun ω => h (X ω)) P ∧ Integrable h (P.map X) ∧
      ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X) := by
  refine ⟨Integrable.of_bound (hh.comp hX).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa using hC (X ω)),
    Integrable.of_bound hh.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa using hC x),
    (source_transfer_real_nonneg P X hX h hh).2⟩

/-- Integrability transfer and the formula for `h` with `h(X)` integrable. -/
theorem source_transfer_integrable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (h : E → ℝ) (hh : Measurable h) :
    (Integrable (fun ω => h (X ω)) P ↔ Integrable h (P.map X)) ∧
      ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X) :=
  ⟨(integrable_map_measure hh.aestronglyMeasurable hX.aemeasurable).symm,
    (source_transfer_real_nonneg P X hX h hh).2⟩

/-- "Regrouper par paquets": for a countable target with measurable singletons,
the expectation is the sum over values weighted by `P(X = x)`. -/
theorem source_transfer_grouping {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable E] [MeasurableSingletonClass E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (h : E → ℝ≥0∞) :
    ∫⁻ ω, h (X ω) ∂P = ∑' x, h x * P (X ⁻¹' {x}) := by
  rw [source_transfer_nonneg P X hX h (measurable_of_countable h), lintegral_countable']
  congr 1
  funext x
  rw [Measure.map_apply hX (measurableSet_singleton x)]

/-- Source endpoint for the displayed formula L80–93 (positive or bounded `h`). -/
theorem source_transfer_formula {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) ∧
    (∀ h : E → ℝ≥0∞, Measurable h → ∫⁻ ω, h (X ω) ∂P = ∫⁻ x, h x ∂(P.map X)) ∧
    (∀ h : E → ℝ, Measurable h → (∀ x, 0 ≤ h x) →
      ∫⁻ ω, ENNReal.ofReal (h (X ω)) ∂P = ∫⁻ x, ENNReal.ofReal (h x) ∂(P.map X) ∧
      ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X)) ∧
    (∀ h : E → ℝ, Measurable h → ∀ C : ℝ, (∀ x, |h x| ≤ C) →
      Integrable (fun ω => h (X ω)) P ∧ Integrable h (P.map X) ∧
      ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X)) :=
  ⟨(source_law_is_probability P X hX).1, fun h hh => source_transfer_nonneg P X hX h hh,
    fun h hh _ => source_transfer_real_nonneg P X hX h hh,
    fun h hh C hC => source_transfer_bounded P X hX h hh C hC⟩

/-- Source endpoint for the last sentence of L80–93 (`h(X)` integrable). -/
theorem source_transfer_integrable_formula {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (h : E → ℝ) (hh : Measurable h) (hi : Integrable (fun ω => h (X ω)) P) :
    Integrable h (P.map X) ∧ ∫ ω, h (X ω) ∂P = ∫ x, h x ∂(P.map X) :=
  ⟨(source_transfer_integrable P X hX h hh).1.mp hi, (source_transfer_integrable P X hX h hh).2⟩

/-! ### L95–96: default real Borel variables -/

/-- The measurable structure used on `ℝ` is its Borel sigma-algebra; a real random
variable is a measurable map into `(ℝ, borel ℝ)`. -/
theorem source_real_variables_borel_default :
    (inferInstance : MeasurableSpace ℝ) = borel ℝ ∧ BorelSpace ℝ ∧ StandardBorelSpace ℝ ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ),
      Measurable X ↔ ∀ s : Set ℝ, MeasurableSet[borel ℝ] s → MeasurableSet (X ⁻¹' s) :=
  ⟨BorelSpace.measurable_eq, inferInstance, inferInstance, fun X => by
    rw [← BorelSpace.measurable_eq (α := ℝ)]; rfl⟩

/-! ### L98–105: basic reflexes -/

/-- `P(A) = 𝔼(1_A)` for an event `A`, in `[0,1] ⊂ [0,∞]` and as real numbers. -/
theorem source_probability_eq_indicator_expectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (hA : MeasurableSet A) :
    P A = ∫⁻ ω, A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P ∧
      P.real A = ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂P :=
  ⟨(lintegral_indicator_one hA).symm, (integral_indicator_one hA).symm⟩

open scoped Classical in
/-- Counting equals summing indicators (finite family, pointwise), hence the
expected count is the sum of the probabilities. -/
theorem source_count_eq_indicator_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    (∀ ω, (((s.filter (fun i => ω ∈ A i)).card : ℕ) : ℝ) =
      ∑ i ∈ s, (A i).indicator (fun _ => (1:ℝ)) ω) ∧
    ∫ ω, (((s.filter (fun i => ω ∈ A i)).card : ℕ) : ℝ) ∂P = ∑ i ∈ s, P.real (A i) := by
  classical
  have hpt : ∀ ω, (((s.filter (fun i => ω ∈ A i)).card : ℕ) : ℝ) =
      ∑ i ∈ s, (A i).indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    rw [Finset.natCast_card_filter]
    simp [Set.indicator]
  refine ⟨hpt, ?_⟩
  simp_rw [hpt]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hA i)
  · intro i _
    exact (integrable_const (1:ℝ)).indicator (hA i)

/-- Countable family: the number of events containing `ω` (in `ℕ∞ ⊂ [0,∞]`) is the
sum of indicators, and its expectation is `∑ P(A_i)` (Tonelli). -/
theorem source_count_eq_indicator_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    (∀ ω, (∑' i, (A i).indicator (fun _ => (1:ℝ≥0∞)) ω) = ({i | ω ∈ A i}.encard : ℝ≥0∞)) ∧
    ∫⁻ ω, ∑' i, (A i).indicator (fun _ => (1:ℝ≥0∞)) ω ∂P = ∑' i, P (A i) := by
  classical
  refine ⟨fun ω => ?_, ?_⟩
  · let S : Set ι := {i | ω ∈ A i}
    rw [← ENNReal.tsum_set_one S, tsum_subtype S (fun _ => (1:ℝ≥0∞))]
    simp only [Set.indicator, S, Set.mem_ofPred_eq]
  · rw [lintegral_tsum (fun i => (measurable_const.indicator (hA i)).aemeasurable)]
    exact tsum_congr fun i => lintegral_indicator_one (hA i)

/-- Divide and conquer: `1 = 1_A + 1_{Aᶜ}`, hence `X = X 1_A + X 1_{Aᶜ}` and the
corresponding splitting of expectations and probabilities. -/
theorem source_indicator_partition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (hA : MeasurableSet A) :
    (∀ ω, A.indicator (fun _ => (1:ℝ)) ω + Aᶜ.indicator (fun _ => (1:ℝ)) ω = 1) ∧
    (∀ X : Ω → ℝ, ∀ ω, X ω = A.indicator X ω + Aᶜ.indicator X ω) ∧
    (∀ X : Ω → ℝ, Integrable X P →
      ∫ ω, X ω ∂P = ∫ ω, A.indicator X ω ∂P + ∫ ω, Aᶜ.indicator X ω ∂P) ∧
    (∀ X : Ω → ℝ≥0∞,
      ∫⁻ ω, X ω ∂P = ∫⁻ ω, A.indicator X ω ∂P + ∫⁻ ω, Aᶜ.indicator X ω ∂P) ∧
    P A + P Aᶜ = P univ := by
  refine ⟨fun ω => ?_, fun X ω => ?_, fun X hX => ?_, fun X => ?_, measure_add_measure_compl hA⟩
  · by_cases h : ω ∈ A <;> simp [h]
  · exact (congrFun (Set.indicator_self_add_compl A X) ω).symm
  · rw [integral_indicator hA, integral_indicator hA.compl, integral_add_compl hA hX]
  · rw [lintegral_indicator hA, lintegral_indicator hA.compl, lintegral_add_compl X hA]

/-- Fubini–Tonelli: sums are integrals against counting measure; nonnegative
series/integrals/expectations commute freely (Tonelli); signed ones commute under
absolute summability/integrability (Fubini). -/
theorem source_fubini_tonelli_exchanges :
    (∀ (f : ℕ → ℝ≥0∞), ∑' n, f n = ∫⁻ n, f n ∂Measure.count) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞),
      (∀ n, AEMeasurable (f n) P) → ∫⁻ ω, ∑' n, f n ω ∂P = ∑' n, ∫⁻ ω, f n ω ∂P) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ),
      (∀ n, AEStronglyMeasurable (f n) P) → (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂P) ≠ ∞ →
      ∫ ω, ∑' n, f n ω ∂P = ∑' n, ∫ ω, f n ω ∂P) ∧
    (∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SFinite μ] [SFinite ν] (f : α → β → ℝ≥0∞), AEMeasurable (uncurry f) (μ.prod ν) →
      ∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f x y ∂μ ∂ν) ∧
    (∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SFinite μ] [SFinite ν] (f : α → β → ℝ), Integrable (uncurry f) (μ.prod ν) →
      ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν) :=
  ⟨fun f => (lintegral_count f).symm,
    fun _ _ hf => lintegral_tsum hf,
    fun _ _ hf hf' => integral_tsum hf hf',
    fun _ _ _ _ _ hf => lintegral_lintegral_swap hf,
    fun _ _ _ _ _ hf => integral_integral_swap hf⟩

end ProSto.Basics
