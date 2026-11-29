import ProSto.Poisson.PpsCharacterizationCountingAtomFactorization

/-! Source `pps-carac` (i) ⇒ (ii): the derived joint atom factorization
identifies the entire finite increment law and hence mutual independence. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_counting_increment_families_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (time : Fin (n+1) → ℝ≥0) (htime : Monotone time) :
    iIndepFun (fun i : Fin n => fun ω => sourcePoissonIidPath E ω (time i.succ) -
      sourcePoissonIidPath E ω (time i.castSucc)) P := by
  let X : Fin n → Ω → ℕ := fun i ω => sourcePoissonIidPath E ω (time i.succ) -
    sourcePoissonIidPath E ω (time i.castSucc)
  have hX (i : Fin n) : Measurable (X i) :=
    ((measurable_sourcePoissonCount _).comp (Measurable.of_eval hE)).sub
      ((measurable_sourcePoissonCount _).comp (Measurable.of_eval hE))
  have hv : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mpr
  apply Measure.ext_of_singleton
  intro counts
  rw [Measure.map_apply hv (measurableSet_singleton counts), Measure.pi_singleton]
  have he : (fun ω i => X i ω) ⁻¹' {counts} = {ω | ∀ i : Fin n, X i ω = counts i} := by
    ext ω
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      exact funext h
  rw [he]
  simp_rw [Measure.map_apply (hX _) (measurableSet_singleton _)]
  exact pps_counting_increment_atoms_factor P E hE rate hr hlaw hind n time htime counts

end ProSto.Poisson
