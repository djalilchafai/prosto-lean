import ProSto.Markov.SourceReversibleMeasureTheorem

/-! Counting a set, normalizing count on finite spaces, and the obstruction
to a uniform probability on a countably infinite space. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem count_measure_cardinality :
    (∀ x : E, Measure.count {x} = 1) ∧
    (∀ F : Set E, Measure.count F = F.encard) ∧
    (Measure.count (univ : Set E)<⊤ ↔ Finite E) :=
  ⟨Measure.count_singleton,fun F => Measure.count_apply F.to_countable.measurableSet,
    Measure.count_apply_lt_top.trans finite_univ_iff⟩

theorem constant_atom_measure_eq_count_multiple (μ : Measure E) (c : ℝ≥0∞) :
    (∀ x, μ {x}=c) ↔ μ=c • Measure.count := by
  constructor
  · intro h
    apply Measure.ext_of_singleton
    intro x
    simp [Measure.smul_apply,h x]
  · rintro rfl x
    simp [Measure.smul_apply]

theorem normalized_count_uniform_law [Finite E] [Nonempty E] :
    let c := (Measure.count (univ : Set E))⁻¹
    IsProbabilityMeasure (c • (Measure.count : Measure E)) ∧
    (∀ x : E, (c • Measure.count) {x}=c) ∧
    ∀ μ : Measure E, IsProbabilityMeasure μ → (∃ a,∀ x, μ {x}=a) → μ=c • Measure.count := by
  intro c
  have mass : Measure.count (univ : Set E)≠0 := Measure.count_ne_zero_iff.mpr univ_nonempty
  have finiteMass := ((count_measure_cardinality (E:=E)).2.2.mpr inferInstance).ne
  have prob : IsProbabilityMeasure (c • (Measure.count : Measure E)) := ⟨ENNReal.inv_mul_cancel mass finiteMass⟩
  refine ⟨prob, by simp [Measure.smul_apply],?_⟩
  rintro μ hμ ⟨a,ha⟩
  have eq := (constant_atom_measure_eq_count_multiple μ a).mp ha
  have unit : a * Measure.count (univ : Set E) = 1 := by
    rw [← hμ.measure_univ]; change (a • Measure.count) univ = μ univ; rw [←eq]
  have val := congrArg (fun z : ℝ≥0∞ => z * c) unit
  have ac : a=c := by
    simpa only [mul_assoc,ENNReal.mul_inv_cancel mass finiteMass,c,mul_one,one_mul] using val
  simpa only [ac] using eq

theorem countably_infinite_no_uniform_probability [Infinite E] :
    ¬ ∃ μ : Measure E, IsProbabilityMeasure μ ∧ ∃ c,∀ x,μ {x}=c := by
  rintro ⟨μ,hμ,c,hc⟩
  have eq := (constant_atom_measure_eq_count_multiple μ c).mp hc
  have bad := hμ.measure_univ
  rw [eq,Measure.smul_apply,smul_eq_mul,Measure.count_apply_infinite infinite_univ] at bad
  by_cases hz : c=0 <;> simp [hz] at bad

end ProSto.Markov
