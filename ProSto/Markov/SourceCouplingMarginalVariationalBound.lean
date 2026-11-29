import ProSto.Markov.SourceSignedTestTotalVariation
import ProSto.Appendices.SourceTotalVariationCoupling

/-! The signed difference of expectations depends only on the marginals;
on any joint realization disagreement bounds their distance. -/
open MeasureTheory ProSto.Appendices Set
noncomputable section
namespace ProSto.Markov
universe u v
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem coupling_marginal_signed_expectation {Ω : Type v} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y) :
    sourceTotalVariation (P.map X) (P.map Y) = (1/2) * sSup (Set.range fun f : {f : E → ℝ // ∀ x, |f x|≤1} =>
      (∫ ω, f.val (X ω) ∂P) - (∫ ω, f.val (Y ω) ∂P)) ∧
    sourceTotalVariation (P.map X) (P.map Y) ≤ (P {ω | X ω ≠ Y ω}).toReal ∧
    ∃ J : Measure (E×E), IsProbabilityMeasure J ∧ J.map Prod.fst=P.map X ∧ J.map Prod.snd=P.map Y ∧
      (J {z | z.1≠z.2}).toReal=sourceTotalVariation (P.map X) (P.map Y) := by
  let : IsProbabilityMeasure (P.map X) := ⟨by rw [Measure.map_apply hX MeasurableSet.univ]; simp⟩
  let : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply hY MeasurableSet.univ]; simp⟩
  obtain ⟨J,hJ,jx,jy,e,opt⟩ := sourceTotalVariation_optimal_coupling.{u,v} (P.map X) (P.map Y)
  refine ⟨?_,opt Ω P X Y hX hY rfl rfl,J,hJ,jx,jy,e⟩
  rw [(source_markov_signed_test_total_variation (P.map X) (P.map Y)).1]
  apply congrArg ((1/2 : ℝ) * ·)
  apply congrArg sSup
  apply congrArg Set.range
  funext f
  rw [integral_map hX.aemeasurable (measurable_of_countable f.val).aestronglyMeasurable,integral_map hY.aemeasurable (measurable_of_countable f.val).aestronglyMeasurable]

end ProSto.Markov
