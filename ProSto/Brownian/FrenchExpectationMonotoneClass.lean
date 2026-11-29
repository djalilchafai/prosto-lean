import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! French 639–650: the correct linear class is bounded measurable Y with
E[1_A Y]=P(A)E[Y], not the class of Y independent of A. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The printed bounded expectation-factorization class. -/
def FrenchExpectationClass (P : Measure Ω) (A : Set Ω) (Y : Ω → ℝ) : Prop :=
  Measurable Y ∧ (∃ C : ℝ, ∀ ω, ‖Y ω‖ ≤ C) ∧
    (∫ ω in A, Y ω ∂P) = P.real A * ∫ ω, Y ω ∂P

/-- Agreement with the source's displayed indicator expectation, on its
original measurable event, with the source's multiplication order. -/
lemma frenchExpectation_indicator_identity (A : Set Ω) (hA : MeasurableSet A)
    (Y : Ω → ℝ) :
    ((∫ ω in A, Y ω ∂P) = P.real A * ∫ ω, Y ω ∂P) ↔
    ((∫ ω, Y ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P) =
      (∫ ω, Y ω ∂P) * P.real A) := by
  have heq : (fun ω => Y ω * A.indicator (fun _ => (1 : ℝ)) ω) = A.indicator Y := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [heq, integral_indicator hA, mul_comm (∫ ω, Y ω ∂P)]

/-- Actual independence implies the French factorization class; its converse
is not asserted for an individual Y. -/
lemma frenchExpectation_of_indep {A : Set Ω} (hA : MeasurableSet A) {Y : Ω → ℝ}
    (hY : Measurable Y) (hb : ∃ C : ℝ, ∀ ω, ‖Y ω‖ ≤ C)
    (hi : IndepFun Y (A.indicator (fun _ => (1 : ℝ))) P) :
    FrenchExpectationClass P A Y := by
  refine ⟨hY, hb, (frenchExpectation_indicator_identity A hA Y).mpr ?_⟩
  have h := hi.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable
    ((measurable_const.indicator hA).aestronglyMeasurable)
  simpa [integral_indicator hA] using h

lemma frenchExpectation_integrable {A : Set Ω} {Y : Ω → ℝ}
    (h : FrenchExpectationClass P A Y) : Integrable Y P := by
  obtain ⟨C, hC⟩ := h.2.1
  exact Integrable.mono' (integrable_const C) h.1.aestronglyMeasurable
    (Eventually.of_forall hC)

lemma frenchExpectation_const (A : Set Ω) (c : ℝ) :
    FrenchExpectationClass P A (fun _ => c) := by
  refine ⟨measurable_const, ⟨‖c‖, fun _ => le_rfl⟩, ?_⟩
  simp [setIntegral_const]

lemma frenchExpectation_add {A : Set Ω} {Y Z : Ω → ℝ}
    (hY : FrenchExpectationClass P A Y) (hZ : FrenchExpectationClass P A Z) :
    FrenchExpectationClass P A (Y + Z) := by
  obtain ⟨CY, hCY⟩ := hY.2.1
  obtain ⟨CZ, hCZ⟩ := hZ.2.1
  have iY := frenchExpectation_integrable hY
  have iZ := frenchExpectation_integrable hZ
  refine ⟨hY.1.add hZ.1, ⟨CY + CZ, fun ω =>
    (norm_add_le _ _).trans (add_le_add (hCY ω) (hCZ ω))⟩, ?_⟩
  simp only [Pi.add_apply, integral_add iY iZ,
    integral_add iY.integrableOn iZ.integrableOn, hY.2.2, hZ.2.2, mul_add]

lemma frenchExpectation_smul {A : Set Ω} {Y : Ω → ℝ}
    (hY : FrenchExpectationClass P A Y) (c : ℝ) :
    FrenchExpectationClass P A (c • Y) := by
  obtain ⟨C, hC⟩ := hY.2.1
  refine ⟨measurable_const.mul hY.1, ⟨|c| * C, fun ω => ?_⟩, ?_⟩
  · simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hY.2.2]
    ring

/-- Literally a vector space, with membership retaining boundedness and
measurability on the arbitrary original probability space. -/
def frenchExpectationSubmodule (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {Y | FrenchExpectationClass P A Y}
  zero_mem' := frenchExpectation_const A 0
  add_mem' := frenchExpectation_add
  smul_mem' c _ h := frenchExpectation_smul h c

/-- Bounded dominated convergence gives the required class stability; the
monotone specialization below derives its common bound from its endpoints. -/
theorem frenchExpectation_bounded_limit {A : Set Ω} {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ n, FrenchExpectationClass P A (Y n)) (hZ : Measurable Z)
    (C : ℝ) (hbound : ∀ n ω, ‖Y n ω‖ ≤ C)
    (hlim : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    FrenchExpectationClass P A Z := by
  have hZbound : ∀ ω, ‖Z ω‖ ≤ C := fun ω =>
    le_of_tendsto ((hlim ω).norm) (Eventually.of_forall fun n => hbound n ω)
  have hfull := tendsto_integral_of_dominated_convergence (μ := P) (F := Y) (f := Z) (fun _ : Ω => C)
    (fun n => (hY n).1.aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  have hpart := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (F := Y) (f := Z) (fun _ : Ω => C) (fun n => (hY n).1.aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  refine ⟨hZ, ⟨C, hZbound⟩, tendsto_nhds_unique hpart ?_⟩
  simpa only [(hY _).2.2] using hfull.const_mul (P.real A)

/-- Stability for an increasing sequence with bounded measurable limit;
no common bound is added as an input. -/
theorem frenchExpectation_monotone_limit {A : Set Ω} {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ n, FrenchExpectationClass P A (Y n)) (hZ : Measurable Z)
    (hZb : ∃ C : ℝ, ∀ ω, ‖Z ω‖ ≤ C)
    (hmono : ∀ ω, Monotone (fun n => Y n ω))
    (hlim : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    FrenchExpectationClass P A Z := by
  obtain ⟨C, hC⟩ := hZb
  obtain ⟨D, hD⟩ := (hY 0).2.1
  apply frenchExpectation_bounded_limit hY hZ (max C D) _ hlim
  intro n ω
  rw [Real.norm_eq_abs, abs_le]
  have hlo := (abs_le.mp (show |Y 0 ω| ≤ D from hD ω)).1
  have hhi := (abs_le.mp (show |Z ω| ≤ C from hC ω)).2
  have hleft := hmono ω (Nat.zero_le n)
  have hright := (hmono ω).ge_of_tendsto (hlim ω) n
  constructor <;> linarith [le_max_left C D, le_max_right C D]

/-- The exact finite-coordinate factorization extension used by the French
footnote, for any original probability space and any real-valued process. -/
theorem frenchExpectation_process_monotone_extension {I : Type*}
    (A : Set Ω) (hA : MeasurableSet A) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P)
    (hfinite : ∀ (J : Finset I) (f : (J → ℝ) →ᵇ ℝ),
      (∫ ω in A, f (fun j => X j ω) ∂P) =
        P.real A * ∫ ω, f (fun j => X j ω) ∂P) :
    IndepFun (A.indicator (fun _ => (1 : ℝ))) (fun ω i => X i ω) P :=
  indicator_indepFun_process_of_bcf hA.nullMeasurableSet hX hfinite

/-- The same extension with literally bounded measurable finite tests, as
in the source, rather than a desired independence premise. -/
theorem frenchExpectation_bounded_measurable_process_extension {I : Type*}
    (A : Set Ω) (hA : MeasurableSet A) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P)
    (hfinite : ∀ (J : Finset I), J.Nonempty → ∀ (f : (J → ℝ) → ℝ), Measurable f →
      (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      (∫ ω in A, f (fun j => X j ω) ∂P) =
        P.real A * ∫ ω, f (fun j => X j ω) ∂P) :
    IndepFun (A.indicator (fun _ => (1 : ℝ))) (fun ω i => X i ω) P := by
  apply frenchExpectation_process_monotone_extension A hA X hX
  intro J f
  by_cases hJ : J.Nonempty
  · apply hfinite J hJ f f.continuous.measurable
    exact ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
  · have heq : (fun ω => f (fun j : J => X j ω)) =
        (fun _ : Ω => f (fun _ : J => 0)) := by
      funext ω
      congr 1
      funext j
      exact (hJ ⟨j.val, j.property⟩).elim
    rw [heq]
    simp

/-- Full expectation-class conclusion for every bounded variable measurable
for the actual generated process sigma algebra. The input tests concern
nonempty finite coordinate sets only; the empty case was derived above. -/
theorem frenchExpectation_generated_sigma_extension {I : Type*}
    (A : Set Ω) (hA : MeasurableSet A) (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hfinite : ∀ (J : Finset I), J.Nonempty → ∀ (f : (J → ℝ) → ℝ), Measurable f →
      (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      (∫ ω in A, f (fun j => X j ω) ∂P) =
        P.real A * ∫ ω, f (fun j => X j ω) ∂P)
    (Y : Ω → ℝ)
    (hY : Measurable[MeasurableSpace.pi.comap (fun ω i => X i ω)] Y)
    (hb : ∃ C : ℝ, ∀ ω, ‖Y ω‖ ≤ C) : FrenchExpectationClass P A Y := by
  have hi := frenchExpectation_bounded_measurable_process_extension A hA X
    (fun i => (hX i).aemeasurable) hfinite
  have hiY : IndepFun (A.indicator (fun _ => (1 : ℝ))) Y P :=
    indep_of_indep_of_le_right hi hY.comap_le
  have hproc : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  exact frenchExpectation_of_indep hA (hY.mono hproc.comap_le le_rfl) hb hiY.symm

end
end ProSto.Brownian
