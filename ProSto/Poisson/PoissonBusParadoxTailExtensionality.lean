import Mathlib

/-! Finite two-dimensional law identification from the actual upper tails.
This supplies the independence inference made in the autobus calculation. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_measure_eq_of_upper_rectangles (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u v : ℝ, μ (Ici u ×ˢ Ici v)=ν (Ici u ×ˢ Ici v)) : μ=ν := by
  have hleft (v : ℝ) :
      (μ.restrict (univ ×ˢ Ici v)).map Prod.fst=
        (ν.restrict (univ ×ˢ Ici v)).map Prod.fst := by
    apply Measure.ext_of_Ici
    intro u
    rw [Measure.map_apply measurable_fst measurableSet_Ici,
      Measure.map_apply measurable_fst measurableSet_Ici,
      Measure.restrict_apply (measurableSet_Ici.preimage measurable_fst),
      Measure.restrict_apply (measurableSet_Ici.preimage measurable_fst)]
    convert h u v using 1 <;> congr 1 <;> ext z <;> simp <;> rfl
  have hrect (A : Set ℝ) (hA : MeasurableSet A) (v : ℝ) :
      μ (A ×ˢ Ici v)=ν (A ×ˢ Ici v) := by
    have hh := congrArg (fun m : Measure ℝ => m A) (hleft v)
    rw [Measure.map_apply measurable_fst hA,Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (hA.preimage measurable_fst),
      Measure.restrict_apply (hA.preimage measurable_fst)] at hh
    convert hh using 1 <;> congr 1 <;> ext z <;> simp
  apply Measure.ext_prod
  intro A B hA hB
  have hright : (μ.restrict (A ×ˢ univ)).map Prod.snd=
      (ν.restrict (A ×ˢ univ)).map Prod.snd := by
    apply Measure.ext_of_Ici
    intro v
    rw [Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.restrict_apply (measurableSet_Ici.preimage measurable_snd),
      Measure.restrict_apply (measurableSet_Ici.preimage measurable_snd)]
    convert hrect A hA v using 1 <;> congr 1 <;> ext z <;> simp [and_comm]
  have hh := congrArg (fun m : Measure ℝ => m B) hright
  rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (hB.preimage measurable_snd),
    Measure.restrict_apply (hB.preimage measurable_snd)] at hh
  convert hh using 1 <;> congr 1 <;> ext z <;> simp [and_comm]

end ProSto.Poisson
