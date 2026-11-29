import ProSto.Brownian.SourceNaturalRightGerm
import ProSto.Brownian.BrownianNullAugmentedFiltration

/-! Completing each natural past by the ambient null events gives a
right-continuous filtration. Countably many right-hand representatives
are assembled before applying the raw right-germ identity modulo nulls. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

theorem null_augmentation_right_germ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    (brownianNullAugmentedFiltration P F).rightCont t =
      brownianNullAugmentedField P (F.rightCont t) := by
  let G := brownianNullAugmentedFiltration P F
  have sub (J : Filtration ℝ≥0 mΩ) {s : ℝ≥0} (h : t < s) : J.rightCont t ≤ J s := by
    rw [Filtration.rightCont_eq]; exact iInf₂_le _ h
  apply le_antisymm
  · intro A hA
    let q := fun n : ℕ => t + bmpropTime n
    have hq (n) : t < q n := lt_add_of_pos_right t (bmpropTime_pos n)
    have hrep (n : ℕ) : ∃ D, MeasurableSet[F (q n)] D ∧ A =ᵐ[P] D :=
      (show MeasurableSet[G (q n)] A from sub G (hq n) A hA).2
    choose D hD he using hrep
    let R := {ω | ∀ᶠ n : ℕ in atTop, ω ∈ D n}
    have hR : MeasurableSet[F.rightCont t] R := by
      rw [Filtration.rightCont_eq,MeasurableSpace.measurableSet_iInf]
      intro s
      rw [MeasurableSpace.measurableSet_iInf]
      intro hs
      obtain ⟨N,hN⟩ := exists_bmpropTime_le (s-t) (tsub_pos_of_lt hs)
      have hqN (n : ℕ) (hn : N ≤ n) : q n ≤ s := by
        calc
          q n ≤ t + (s-t) := add_le_add_right ((bmpropTime_antitone hn).trans hN) t
          _ = s := add_tsub_cancel_of_le hs.le
      have hR' : R = ⋃ m : ℕ, ⋂ j : ℕ, D (N+m+j) := by
        ext ω
        simp only [R,mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
        constructor
        · rintro ⟨m,hm⟩
          exact ⟨m,fun j => hm _ (by omega)⟩
        · rintro ⟨m,hm⟩
          refine ⟨N+m,fun n hn => ?_⟩
          simpa only [Nat.add_sub_of_le hn] using hm (n-(N+m))
      rw [hR']
      exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun j =>
        F.mono (hqN _ (by omega)) _ (hD _)
    refine ⟨G.rightCont.le t A hA,R,hR,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hh
    change (ω ∈ A) = (∀ᶠ n : ℕ in atTop, ω ∈ D n)
    simp only [← hh, eventually_const]
  · rintro A ⟨ha,D,hD,he⟩
    change MeasurableSet[G.rightCont t] A
    rw [Filtration.rightCont_eq,MeasurableSpace.measurableSet_iInf]
    intro s
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun hs => ⟨ha,D,sub F hs D hD,he⟩

theorem brownian_null_augmented_natural_rightContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r)) :
    let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
    (brownianNullAugmentedFiltration P F).rightCont = brownianNullAugmentedFiltration P F := by
  let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
  let G := brownianNullAugmentedFiltration P F
  apply le_antisymm _ G.le_rightCont
  intro t
  rw [null_augmentation_right_germ]
  rintro A ⟨ha,D,hD,he⟩
  obtain ⟨E,hE,he'⟩ := (brownian_natural_right_germ_mod_null hB hm t).2 D hD
  exact ⟨ha,E,hE,he.trans he'⟩

end ProSto.Brownian
