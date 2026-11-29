import ProSto.Markov.SourceMeetingExpectationPartition
import ProSto.Markov.SourceDoblinPathwiseBoundary

/-! The signed-test coupling estimate and the strict counterexample to the
printed final equality when the test has supremum norm less than one. -/
open MeasureTheory Set ProSto.Basics
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem source_meeting_survival_test_bound [Nonempty E] (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hk : R.transition = S.transition)
    (n : ℕ) (f : E → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let P := S.measure.prod R.measure
    let X := fun ω => f ((independentProductTrajectory S R ω n).1)
    let Y := fun ω => f ((independentProductTrajectory S R ω n).2)
    let A := {ω | (n : WithTop ℕ) < independentMeetingTime S R ω}
    let C := sSup (range fun x => |f x|)
    |(∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P)| ≤ (∫ ω in A, |X ω-Y ω| ∂P) ∧
    (∫ ω in A, |X ω-Y ω| ∂P) ≤ 2*C*P.real A ∧ 2*C*P.real A ≤ 2*P.real A := by
  let := S.probability
  let := R.probability
  intro P X Y A C
  have ht := independentMeetingTime_isStoppingTime S R hk
  have ha : MeasurableSet A := ht.measurableSpace_le _ (ht.measurableSet_gt' n)
  have compA : Aᶜ = {ω | independentMeetingTime S R ω ≤ (n : WithTop ℕ)} := by
    ext ω; change (¬ (n : WithTop ℕ) < independentMeetingTime S R ω) ↔ _; exact not_lt
  obtain ⟨ix,iy,cancel⟩ := independentMeeting_bounded_test_post_identity S R hk n f ⟨1,zero_le_one,hf⟩
  have iX : Integrable X P := ix
  have iY : Integrable Y P := iy
  have ce : (∫ ω in Aᶜ, X ω ∂P) = ∫ ω in Aᶜ, Y ω ∂P := by
    have hmA : MeasurableSet {ω | independentMeetingTime S R ω ≤ (n : WithTop ℕ)} :=
      ht.measurableSpace_le _ (ht.measurableSet_le' n)
    rw [compA]
    exact (integral_indicator (μ:=P) hmA (f:=X)).symm.trans
      (cancel.trans (integral_indicator (μ:=P) hmA (f:=Y)))
  have dif : (∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P) = ∫ ω in A, X ω-Y ω ∂P := by
    rw [integral_sub iX.integrableOn iY.integrableOn,← integral_add_compl ha iX,
        ← integral_add_compl ha iY,ce]
    ring
  have ub : BddAbove (range fun x => |f x|) := ⟨1,by rintro _ ⟨x,rfl⟩; exact hf x⟩
  have leC (x : E) : |f x| ≤ C := le_csSup ub ⟨x,rfl⟩
  have C1 : C ≤ 1 := csSup_le (range_nonempty _) (fun _ ⟨x,e⟩ => e ▸ hf x)
  refine ⟨?_,?_,?_⟩
  · rw [dif]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=P.restrict A) (fun ω => X ω - Y ω))
  · calc
      (∫ ω in A, |X ω-Y ω| ∂P) ≤ ∫ _ in A, 2*C ∂P :=
        setIntegral_mono_on (iX.sub iY).abs.integrableOn (integrable_const _) ha fun ω _ =>
          (abs_sub _ _).trans (by have h1 := leC ((independentProductTrajectory S R ω n).1)
                                  have h2 := leC ((independentProductTrajectory S R ω n).2)
                                  change _ ≤ 2*C; dsimp only [X,Y]; linarith)
      _ = _ := by simp [mul_comm]
  · exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

theorem source_meeting_test_norm_equality_counterexample :
    ∃ (S : SourceMarkovProcess FairBitSequence (Fin 2)) (f : Fin 2 → ℝ),
      (∀ x, |f x| ≤ 1) ∧
      (∀ x y, sourceKernelLeads S.transition x y) ∧
      (∀ x, chapterPositiveRecurrent S.transition S.transition_row_sum x) ∧
      (∀ x, sourceKernelPeriod (fun _ _ : Fin 2 => (1/2:ℝ)) x=1) ∧
      S.transition = realKernelENN (fun _ _ : Fin 2 => (1/2:ℝ)) ∧
      let A := {ω | (0 : WithTop ℕ) < independentMeetingTime S S ω}
      2 * sSup (range fun x => |f x|) * (S.measure.prod S.measure).real A <
        2 * (S.measure.prod S.measure).real A := by
  obtain ⟨S,_,hk,hi,hr,hper,_,law,_,_⟩ := source_doblin_law_without_path_limit
  let := S.probability
  refine ⟨S,fun _ => 0,by simp,hi,hr,hper,hk,?_⟩
  intro A
  have mass (b : Fin 2) : S.measure {ω | S.trajectory ω 0=b} = 1/2 := by
    change S.measure ((fun ω => S.trajectory ω 0) ⁻¹' {b}) = _
    rw [← Measure.map_apply (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton b),law]
    fin_cases b <;> norm_num [fairBitLaw]
  let B := {ω | S.trajectory ω 0 = 0} ×ˢ {ω | S.trajectory ω 0 = 1}
  have incl : B ⊆ A := by
    intro ω h
    apply (sourcePathFirstHit_survival couplingDiagonal (independentProductTrajectory S S ω) 0).2
    rintro ⟨j,hj,eq⟩
    have : j=0 := by omega
    subst j
    change S.trajectory ω.1 0 = S.trajectory ω.2 0 at eq
    exact Fin.zero_ne_one ((h.1.symm.trans eq).trans h.2)
  have pos : 0 < (S.measure.prod S.measure) A := lt_of_lt_of_le (b:= (S.measure.prod S.measure) B)
    (by rw [show B = _ from rfl, Measure.prod_prod,mass,mass]; norm_num) (measure_mono incl)
  have pr : 0 < (S.measure.prod S.measure).real A := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  simpa using (show (0:ℝ)<2*(S.measure.prod S.measure).real A by positivity)

end ProSto.Markov
