import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Max

/-! Finite ordered-increment factorization from the source definition
`bmfiltr` / `bmfourierlaplace(ii)`. Independence of each new increment from
the past implies joint factorization with any earlier past event. This is
not a full-path weak Markov premise. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Brownian

 theorem filtered_increment_rectangle_factorization
    {Ω I V : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder I]
    [MeasurableSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : I → MeasurableSpace Ω) (X : I → Ω → V)
    (hind : ∀ i, Indep (MeasurableSpace.comap (X i) inferInstance) (m i) P)
    (hpast : ∀ i j, j < i → Measurable[m i] (X j))
    (A : Set Ω) (hA : ∀ i, MeasurableSet[m i] A)
    (s : Finset I) (D : I → Set V) (hD : ∀ i, MeasurableSet (D i)) :
    P (A ∩ ⋂ i ∈ s, X i ⁻¹' D i) = P A * ∏ i ∈ s, P (X i ⁻¹' D i) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hlt ih =>
    have hnot : i ∉ s := fun hi => lt_irrefl i (hlt i hi)
    have hprev : MeasurableSet[m i] (A ∩ ⋂ j ∈ s, X j ⁻¹' D j) :=
      (hA i).inter (MeasurableSet.biInter s.countable_toSet
        (fun j hj => (hD j).preimage (hpast i j (hlt j hj))))
    have hnow : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (X i ⁻¹' D i) :=
      (measurable_iff_comap_le.mpr le_rfl) (hD i)
    have hfac := (hind i).indepSet_of_measurableSet hnow hprev
    have he : A ∩ (⋂ j ∈ insert i s, X j ⁻¹' D j) =
        (X i ⁻¹' D i) ∩ (A ∩ ⋂ j ∈ s, X j ⁻¹' D j) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_insert]
      constructor
      · rintro ⟨hAω, hω⟩
        exact ⟨hω i (Or.inl rfl), hAω, fun j hj => hω j (Or.inr hj)⟩
      · rintro ⟨hiω, hAω, hω⟩
        exact ⟨hAω, fun j hj => hj.elim (fun he => he ▸ hiω) (hω j)⟩
    rw [he, hfac.measure_inter_eq_mul, ih, Finset.prod_insert hnot]
    ring

end ProSto.Brownian
