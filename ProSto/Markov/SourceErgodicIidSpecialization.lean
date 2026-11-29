import ProSto.Markov.SourceErgodicSignedAverages
import ProSto.Markov.SourceIidInvariantLaw
import ProSto.Markov.SourceIidGeometricReturnTime

/-! The iid specialization of the ergodic theorem on the given sample space. -/
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem ergodic_iid_common_law_specialization
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (hl : ∀ n, HasLaw (X n) μ P)
    (hi : iIndepFun X P) (hp : ∀ x : E, 0 < μ {x}) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = (fun ω n => X n ω) ∧
      S.transition = iidProbabilityKernel (fun z => μ {z}) ∧
      (∀ x y, sourceKernelLeads S.transition x y) ∧
      (∀ x, chapterPositiveRecurrent S.transition S.transition_row_sum x) ∧
      chapterInvariantMeasure S.transition μ ∧
      ∀ f : E → ℝ, Integrable f μ →
        iIndepFun (fun n => f ∘ X n) P ∧ (∀ n, HasLaw (f ∘ X n) (μ.map f) P) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => (∑ j ∈ Finset.range n, f (X j ω))/(n:ℝ)) atTop
          (𝓝 (∫ z, f z ∂μ)) := by
  obtain ⟨S,hP,hX,hK,hinv⟩ := iid_common_distribution_is_invariant P μ X hm hi hl
  have hsum := probabilityMeasure_atom_sum μ inferInstance
  have ir : ∀ x y, sourceKernelLeads S.transition x y := by
    rw [hK]
    exact iidProbabilityKernel_irreducible _ hp
  have hpos (x : E) : chapterPositiveRecurrent S.transition S.transition_row_sum x := by
    have h := (iid_common_law_recurrent (fun z => μ {z}) hsum hp).2 x
    have hs := (iid_positive_return_distribution_mean _ hsum hp x).2.2
    have hfin : canonicalMeanReturnTime _ _ x < ⊤ := hs ▸ ENNReal.div_lt_top ENNReal.one_ne_top (hp x).ne'
    generalize_proofs hrow at h hfin ⊢
    simpa only [chapterPositiveRecurrent,hK] using And.intro h hfin
  refine ⟨S,hP,hX,hK,ir,hpos,hinv,?_⟩
  intro f hf
  have mf : Measurable f := measurable_of_countable f
  have fmap : HasLaw f (μ.map f) μ := ⟨mf.aemeasurable,rfl⟩
  refine ⟨hi.comp (fun _ => f) (fun _ => mf),fun n => fmap.comp (hl n),?_⟩
  have h := ((ergodic_null_and_positive_time_averages S ir (fun x => (hpos x).1)).2
    hpos μ inferInstance hinv.2.2 f hf).2
  simpa only [hP,hX] using h

end ProSto.Markov
