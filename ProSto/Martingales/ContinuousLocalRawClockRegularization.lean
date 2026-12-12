import ProSto.Martingales.ContinuousLocalSourceDefinitions
import ProSto.Martingales.ContinuousLocalNullAugmentation

/-! Actual raw clock regularization on an explicitly complete auxiliary
filtration. The original source filtration is not assumed complete; this
helper is applied only after its genuine completion has been constructed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_raw_clock_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} (hF : BrownianCompleteFiltration P F)
    (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (h0 : ∀ᵐ ω ∂P, A 0 ω=0) (hm : ∀ᵐ ω ∂P, Monotone (fun t => A t ω)) :
    ∃ C : ℝ≥0 → Ω → ℝ, StronglyAdapted F C ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ ω, C 0 ω=0) ∧
      (∀ ω, Monotone (fun t => C t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, A t ω=C t ω) := by
  classical
  let good (ω : Ω) := Continuous (fun t => A t ω) ∧ A 0 ω=0 ∧ Monotone (fun t => A t ω)
  have hg : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hc,h0,hm] with ω hω hz hi
    exact ⟨hω,hz,hi⟩
  obtain ⟨E,hsub,hEm,hE⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hE0 : MeasurableSet[F 0] E := hF E hE
  let C : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ E then 0 else A t ω
  have hgood (ω : Ω) (hω : ω ∉ E) : good ω := by
    by_contra hn
    exact hω (hsub hn)
  have hadapt : StronglyAdapted F C := by
    intro t
    exact (measurable_const.ite (F.mono bot_le E hE0) (ha t).measurable).stronglyMeasurable
  refine ⟨C,hadapt,?_,?_,?_,?_⟩
  · intro ω
    by_cases hω : ω ∈ E
    · simpa only [C,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).1
  · intro ω
    by_cases hω : ω ∈ E
    · simp [C,hω]
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).2.1
  · intro ω
    by_cases hω : ω ∈ E
    · simpa only [C,ite_eq_left hω] using (monotone_const : Monotone (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).2.2
  · have hne : ∀ᵐ ω ∂P, ω ∉ E := by apply ae_iff.mpr;simpa using hE
    filter_upwards [hne] with ω hω
    intro t
    simp [C,hω]

end
end ProSto.Martingales
