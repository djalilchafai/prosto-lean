import ProSto.Markov.ExcursionRewardPerVisitStrongLaw

/-! Source `lgn-markov`: every original invariant measure is a positive
multiple of the actual return occupation measure. Thus its original L¹
assumption supplies excursion integrability; no probability normalization or
finite total mass is imposed. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem sourceMeasure_has_positive_atom (μ : Measure E) (hne : μ ≠ 0) :
    ∃ z, 0 < μ {z} := by
  by_contra! h
  apply hne
  apply Measure.ext_of_singleton
  intro y
  exact le_antisymm (h y) bot_le

/-- The exact proportionality used in the printed proof, for actual measures. -/
theorem returnOccupationMeasure_eq_inv_smul_invariant
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) :
    returnOccupationMeasure K hK x = (μ {x})⁻¹ • μ := by
  apply Measure.ext_of_singleton
  intro y
  rw [returnOccupationMeasure, Measure.sum_smul_dirac_singleton, Measure.smul_apply, smul_eq_mul]
  rw [← invariant_ratio_eq_canonicalReturnOccupation_of_recurrent K hK
    (fun z => μ {z}) hInv hfinite (sourceMeasure_has_positive_atom μ hne) hirr x
    ((sourceStateRecurrent_iff_actual_return K hK x).mp hrec) y]
  rw [div_eq_mul_inv, mul_comm]

/-- Original μ-integrability gives the needed actual excursion integrability. -/
theorem integrable_returnOccupationMeasure_of_invariant
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : Integrable f μ) :
    Integrable f (returnOccupationMeasure K hK x) := by
  rw [returnOccupationMeasure_eq_inv_smul_invariant K hK hirr μ hfinite hne hInv x hrec]
  apply hf.smul_measure
  exact ENNReal.inv_ne_top.mpr
    (invariantENNWeight_pos_of_irreducible K (fun y => μ {y}) hInv
      (sourceMeasure_has_positive_atom μ hne) hirr x).ne'

/-- Literal source μ_x f=(μ f)/μ(x), for an arbitrary source invariant μ. -/
theorem integral_returnOccupationMeasure_eq_scaled
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) :
    (∫ y, f y ∂returnOccupationMeasure K hK x) = (μ {x}).toReal⁻¹ * ∫ y, f y ∂μ := by
  rw [returnOccupationMeasure_eq_inv_smul_invariant K hK hirr μ hfinite hne hInv x hrec,
    integral_smul_measure, ENNReal.toReal_inv]
  rfl

/-- The source R_n(f) limit under the original invariant-measure assumptions. -/
theorem canonical_invariant_reward_per_visit_strongLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n u v)
    (μ : Measure E) (hfinite : ∀ y, μ {y} ≠ ⊤) (hne : μ ≠ 0)
    (hInv : InvariantENNWeight K (fun y => μ {y})) (x : E)
    (hrec : sourceStateRecurrent K hK x) (f : E → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      Tendsto (fun n => pathRewardSum f n ω / (singletonVisitCount x ω n : ℝ)) atTop
        (𝓝 ((μ {x}).toReal⁻¹ * ∫ y, f y ∂μ)) := by
  have hi := integrable_returnOccupationMeasure_of_invariant K hK hirr μ hfinite hne hInv x hrec f hf
  have hh := canonical_reward_per_visit_strongLaw K hK x hrec f hi
  rwa [integral_returnOccupationMeasure_eq_scaled K hK hirr μ hfinite hne hInv x hrec f] at hh

end ProSto.Markov
