import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.SourceIidCommonLawChain

/-! Any i.i.d. sequence is a homogeneous chain preserving its common law.
French invariant-measure example, lines 1660–1662. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProSto.Markov

theorem iid_common_distribution_is_invariant {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hl : ∀ n, HasLaw (X n) μ P) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = (fun ω n => X n ω) ∧
      S.transition = iidProbabilityKernel (fun x => μ {x}) ∧ chapterInvariantMeasure S.transition μ := by
  classical
  obtain ⟨S,hP,hX,hν,hK⟩ := iid_common_law_original_chain P μ X hm hi hl
  refine ⟨S,hP,hX,hK,NeZero.ne μ,fun _ => measure_ne_top _ _,?_⟩
  intro y
  rw [hK]
  change (∑' z, μ {y} * μ {z}) = μ {y}
  rw [ENNReal.tsum_mul_left,probabilityMeasure_atom_sum _ inferInstance,mul_one]

end ProSto.Markov
