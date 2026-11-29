import ProSto.Markov.SourceWrightFisherMarkov
import Mathlib.Probability.ConditionalProbability

/-! The count martingale and actual conditional binomial reproduction law. -/
open MeasureTheory ProbabilityTheory ProSto.Markov Set
open scoped ENNReal ProbabilityTheory
namespace ProSto.Martingales

theorem source_wright_fisher_martingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) [NeZero N] (V : (j : ℕ) → Ω → WrightFisherDriver N j)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) P) :
    ∃ S : SourceMarkovProcess Ω (Fin (N+1)), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω) ∧
      (∀ n ω, (S.trajectory ω (n+1)).val =
        ∑ i : Fin N, if ((V (n+1) ω i : unitInterval) : ℝ) ≤ (S.trajectory ω n).val / (N:ℝ) then 1 else 0) ∧
      (∀ n (a : Fin (n+1) → Fin (N+1)),
        let H := {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i}
        P H ≠ 0 → (P[|H]).map (fun ω => (S.trajectory ω (n+1)).val) =
          Bin(N,wrightFisherFrequency (a (Fin.last n)))) ∧
      Martingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) P := by
  obtain ⟨S,hP,_,h0,hstep,hK⟩ := wrightFisher_original_chain P V hm hi hu
  refine ⟨S,hP,h0,?_,?_,hP ▸ wrightFisher_chain_martingale S (fun _ _ => by rw [hK])⟩
  · intro n ω
    rw [hstep]
    exact Finset.card_filter (fun i : Fin N => V (n+1) ω i ≤ wrightFisherFrequency (S.trajectory ω n)) Finset.univ
  · intro n a H hpos
    let Y := fun ω => S.trajectory ω (n+1)
    let x := a (Fin.last n)
    have hY : Measurable Y := sourceMarkovProcess_coordinate_measurable S _
    have hH : MeasurableSet H := by
      have he : H = ⋂ i : Fin (n+1), {ω | S.trajectory ω i.val = a i} := by ext ω; simp [H]
      rw [he]; exact MeasurableSet.iInter (fun i => (measurableSet_singleton _).preimage (sourceMarkovProcess_coordinate_measurable S _))
    have hp : (P[|H]).map Y = wrightFisherRow x := by
      apply Measure.ext_of_singleton
      intro y
      rw [Measure.map_apply hY (measurableSet_singleton _),cond_apply hH,mul_comm,←div_eq_mul_inv]
      have h := S.markov_conditional n a y (hP ▸ hpos)
      rw [hP,hK] at h
      exact h
    change (P[|H]).map (Fin.val ∘ Y) = _
    rw [←Measure.map_map (measurable_of_countable Fin.val) hY,hp,wrightFisherRow_binomial]

end ProSto.Martingales
