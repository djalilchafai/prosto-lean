import ProSto.Markov.SourcePolyaUrnMarkov

/-! The original Polya urn proportions as a bounded martingale. -/
open MeasureTheory ProbabilityTheory ProSto.Markov
namespace ProSto.Martingales

theorem source_polya_urn_proportion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → unitInterval)
    (hm : ∀ n, Measurable (U n)) (hi : iIndepFun U P) (hu : ∀ n, HasLaw (U n) volume P) :
    ∃ S : SourceMarkovProcess Ω (ℕ × ℕ), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = (1,1)) ∧
      (let X := fun n ω => S.trajectory ω n
       let M := fun n ω => ((X n ω).1 : ℝ) / ((n:ℝ)+2)
       (∀ n ω, (X n ω).1 + (X n ω).2 = n+2 ∧
          M n ω = ((X n ω).1 : ℝ) / ((X n ω).1 + (X n ω).2) ∧
          0 ≤ M n ω ∧ M n ω ≤ 1) ∧
       (∀ n ω, X (n+1) ω =
         ((X n ω).1 + if (U n ω : ℝ) ≤ M n ω then 1 else 0,
          (X n ω).2 + if M n ω < (U n ω : ℝ) then 1 else 0)) ∧
       Martingale M (sourceMarkovProcessFiltration S) P) := by
  obtain ⟨S,hP,ht,h0,hstep,hK⟩ := polya_original_count_chain P U hm hi hu
  refine ⟨S,hP,h0,?_⟩
  intro X M
  have hfrac (n : ℕ) (ω : Ω) : (polyaWhiteFraction (X n ω) : ℝ) = M n ω := by
    change (polyaWhiteFraction (S.trajectory ω n) : ℝ) = ((S.trajectory ω n).1 : ℝ) / (n+2)
    rw [ht]; exact polya_white_fraction_at_time _ _
  refine ⟨fun n ω => ⟨?_,(hfrac n ω).symm,(hfrac n ω) ▸ (polyaWhiteFraction _).2.1,
    (hfrac n ω) ▸ (polyaWhiteFraction _).2.2⟩,?_,?_⟩
  · change (S.trajectory ω n).1 + (S.trajectory ω n).2 = _
    rw [ht]; exact polya_total_count _ _
  · intro n ω
    change S.trajectory ω (n+1) = _
    rw [hstep]
    change polyaUpdate (X n ω) (U n ω) = _
    rw [←hfrac]
    by_cases h : U n ω ≤ polyaWhiteFraction (X n ω)
    · simp [polyaUpdate,h,show (U n ω : ℝ) ≤ _ from h,not_lt.mpr h]
    · have h' := lt_of_not_ge h
      simp [polyaUpdate,h,show ¬ (U n ω : ℝ) ≤ _ from h,show (_:ℝ) < U n ω from h']
  · have h := polya_white_fraction_martingale S (fun _ _ => by rw [hK])
    rw [hP] at h
    simpa only [show (fun n ω => (polyaWhiteFraction (S.trajectory ω n) : ℝ)) = M from
      funext fun n => funext (hfrac n)] using h

end ProSto.Martingales
