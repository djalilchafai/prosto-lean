import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! Initial-state decomposition for an arbitrary measurable trajectory event,
derived from the actual canonical initial restrictions and cylinder law. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem sourceMarkov_initial_event_mixture (S : SourceMarkovProcess Ω E) (default : E)
    (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    S.measure (S.trajectory ⁻¹' C)=∑' x,S.initialLaw x*
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C := by
  let L := canonicalSourceLaw S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum default
  have hm : Measure.map S.trajectory S.measure=L.measure := sourceMarkovProcess_map_eq_canonical S default
  rw [← Measure.map_apply S.measurable_trajectory hC,hm]
  have hset : (⋃ x : E,C∩{ω | ω 0=x})=C := by ext ω; simp
  have hdisj : Pairwise (fun x y : E => Disjoint (C∩{ω | ω 0=x}) (C∩{ω | ω 0=y})) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro ω hx hy
    exact hxy (hx.2.symm.trans hy.2)
  have hi (x : E) : MeasurableSet {ω : ℕ → E | ω 0=x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  conv_lhs => rw [← hset]
  rw [measure_iUnion hdisj (fun x => hC.inter (hi x))]
  apply tsum_congr
  intro x
  have hh := congrArg (fun μ : Measure (ℕ → E) => μ C)
    (canonicalSourceLaw_restrict_initial S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum default x)
  simpa only [Measure.restrict_apply hC,Measure.smul_apply,smul_eq_mul] using hh

end ProSto.Markov
