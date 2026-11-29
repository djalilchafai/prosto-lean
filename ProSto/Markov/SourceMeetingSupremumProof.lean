import ProSto.Markov.SourceMeetingSurvivalTestBound
import ProSto.Markov.SourceCouplingMarginalVariationalBound

/-! Taking the signed test supremum in the two-chain survival bound. -/
open MeasureTheory Set ProSto.Appendices
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E] [Nonempty E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem original_meeting_supremum_bound (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hk : R.transition=S.transition) (n : ℕ) :
    let P := S.measure.prod R.measure
    let X := fun ω => (independentProductTrajectory S R ω n).1
    let Y := fun ω => (independentProductTrajectory S R ω n).2
    let A := {ω | (n : WithTop ℕ) < independentMeetingTime S R ω}
    let ν₁ := S.measure.map (fun ω => S.trajectory ω 0)
    let ν₂ := R.measure.map (fun ω => R.trajectory ω 0)
    let d := sourceTotalVariation (sourceKernelLawMeasure S.transition ν₁ n)
      (sourceKernelLawMeasure S.transition ν₂ n)
    d = (1/2)*sSup (range fun f : {f : E → ℝ // ∀ z, |f z| ≤ 1} =>
      (∫ ω, f.val (X ω) ∂P) - (∫ ω, f.val (Y ω) ∂P)) ∧
    d ≤ P.real A := by
  intro P X Y A ν₁ ν₂ d
  let := S.probability
  let := R.probability
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have mx : Measurable X := (sourceMarkovProcess_coordinate_measurable S n).comp measurable_fst
  have my : Measurable Y := (sourceMarkovProcess_coordinate_measurable R n).comp measurable_snd
  have marg := independentProductSourceProcess_coordinate_laws S R n
  have eq : d = (1/2)*sSup (range fun f : {f : E → ℝ // ∀ z, |f z| ≤ 1} =>
      (∫ ω, f.val (X ω) ∂P) - (∫ ω, f.val (Y ω) ∂P)) := by
    have h := (coupling_marginal_signed_expectation P X Y mx my).1
    dsimp only [d,ν₁,ν₂]
    rw [← sourceMarkov_timeLaw_eq_initialAction S,← hk,← sourceMarkov_timeLaw_eq_initialAction R,
      ← marg.1,← marg.2]
    exact h
  refine ⟨eq,?_⟩
  rw [eq]
  have lep : sSup (range fun f : {f : E → ℝ // ∀ z, |f z| ≤ 1} =>
      (∫ ω, f.val (X ω) ∂P) - (∫ ω, f.val (Y ω) ∂P)) ≤ 2*P.real A := by
    let : Nonempty {f : E → ℝ // ∀ z, |f z| ≤ 1} := ⟨⟨fun _ => 0,by simp⟩⟩
    apply csSup_le (range_nonempty _)
    rintro _ ⟨f,rfl⟩
    have h := source_meeting_survival_test_bound S R hk n f.val f.property
    exact (le_abs_self _).trans (h.1.trans (h.2.1.trans h.2.2))
  linarith

end ProSto.Markov
