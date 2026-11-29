import ProSto.Conditioning.SourceNoiseCoordinateCorrectedCompanion
import ProSto.Conditioning.SourceConvexArchiveLossBoundary
import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! A genuine finite original-space countermodel to dropping dependence
on the SECOND displayed coordinate in independent-noise averaging.
An unrelated/undefined auxiliary coordinate cannot justify replacing
the conditional expectation by an unconditional constant. The literal
undefined-z source comment itself is not declared a well-formed false theorem. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Conditioning

theorem sourceNoiseCoordinate_observed_input_ne_mean (i : Fin 2) :
    sourceConvexArchiveLossInput i ≠
      ∫ j, sourceConvexArchiveLossInput j ∂sourceConvexArchiveLossProbability := by
  rw [sourceConvexArchive_loss_input_mean]
  fin_cases i <;> norm_num [sourceConvexArchiveLossInput]

theorem sourceNoiseCoordinate_missing_second_restriction_counterexample :
    let P := sourceConvexArchiveLossProbability
    let B := (inferInstance : MeasurableSpace (Fin 2))
    let X : Fin 2 → Unit := fun _ => ()
    let Y := sourceConvexArchiveLossInput
    let f : Unit × ℝ → ℝ := Prod.snd
    let hi : Integrable (fun ω => f (X ω,Y ω)) P :=
      sourceConvexArchive_loss_input_L2.integrable (by norm_num)
    Measurable X ∧ Measurable Y ∧ Measurable f ∧
      Indep (MeasurableSpace.comap X inferInstance) B P ∧
      (f ((),0) ≠ f ((),4)) ∧
      (∀ᵐ ω ∂P, sourceSignedConditionalCandidate P B le_rfl
        (fun ω => f (X ω,Y ω)) hi ω ≠ ∫ v, f (X v,Y v) ∂P) ∧
      ¬ (sourceSignedConditionalCandidate P B le_rfl (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
        fun _ => ∫ v, f (X v,Y v) ∂P) := by
  dsimp only
  have hm : Measurable sourceConvexArchiveLossInput := measurable_of_countable _
  have hi := sourceConvexArchive_loss_input_L2.integrable (by norm_num)
  have he := sourceSignedCandidate_projection sourceConvexArchiveLossProbability
    (inferInstance : MeasurableSpace (Fin 2)) le_rfl sourceConvexArchiveLossInput hi hm
  have hn : ∀ᵐ ω ∂sourceConvexArchiveLossProbability,
      sourceSignedConditionalCandidate sourceConvexArchiveLossProbability
        (inferInstance : MeasurableSpace (Fin 2)) le_rfl sourceConvexArchiveLossInput hi ω ≠
          ∫ v, sourceConvexArchiveLossInput v ∂sourceConvexArchiveLossProbability := by
    filter_upwards [he] with ω hω
    rw [hω]
    exact sourceNoiseCoordinate_observed_input_ne_mean ω
  refine ⟨measurable_const,hm,measurable_snd,?_,by norm_num,hn,?_⟩
  · simpa only [MeasurableSpace.comap_const] using
      (indep_bot_left (inferInstance : MeasurableSpace (Fin 2)) :
        Indep ⊥ inferInstance sourceConvexArchiveLossProbability)
  · intro h
    obtain ⟨ω,hno,hy⟩ := (hn.and h).exists
    exact hno hy

end ProSto.Conditioning
