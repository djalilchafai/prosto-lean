import ProSto.Markov.SourceMarkovUnboundedConditionalMean
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies

/-! The French Dynkin criterion for a function of a countable-state Markov
chain, with genuine original-space trajectories and homogeneous rows. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSingletonClass E] [MeasurableSingletonClass F] [Countable E] [Countable F]

omit [MeasurableSpace F] [MeasurableSingletonClass F] [Countable F] in
private theorem image_history_joint (S : SourceMarkovProcess Ω E) (f : E → F)
    (Q : F → F → ℝ≥0∞)
    (hq : ∀ x b, transitionRowMeasure S.transition x (f ⁻¹' {b}) = Q (f x) b)
    (n : ℕ) (a : Fin (n+1) → F) (b : F) :
    S.measure {ω | (∀ j : Fin (n+1), f (S.trajectory ω j.val) = a j) ∧
        f (S.trajectory ω (n+1)) = b} =
      Q (a (Fin.last n)) b * S.measure {ω | ∀ j : Fin (n+1), f (S.trajectory ω j.val) = a j} := by
  let :=  S.probability
  let W := generalPathPrefix S.trajectory n
  let A := {v : Fin (n+1) → E | ∀ j, f (v j) = a j}
  let B := f ⁻¹' {b}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hW : Measurable W := Measurable.of_eval (fun j => sourceMarkovProcess_coordinate_measurable S j.val)
  have hm := hW.prodMk (sourceMarkovProcess_coordinate_measurable S (n+1))
  have he := congrArg (fun μ : Measure ((Fin (n+1) → E) × E) => μ (A ×ˢ B))
    (sourceMarkovProcess_history_next_law S n)
  change S.measure.map (fun ω => (W ω,S.trajectory ω (n+1))) (A ×ˢ B) =
    (S.measure.map W ⊗ₘ sourceHistoryTransitionKernel S n) (A ×ˢ B) at he
  rw [Measure.map_apply hm (hA.prod hB),Measure.compProd_apply_prod hA hB] at he
  change S.measure ((fun ω => (W ω,S.trajectory ω (n+1))) ⁻¹' (A ×ˢ B)) = _
  rw [he]
  calc
    _ = ∫⁻ _ in A, Q (a (Fin.last n)) b ∂S.measure.map W := by
      apply setLIntegral_congr_fun hA
      intro v hv
      change transitionRowMeasure S.transition (v (Fin.last n)) B = _
      rw [hq,hv (Fin.last n)]
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Measure.map_apply hW hA]; rfl

/-- When the transition mass of each observed fiber depends only on the
present observation, the mapped original trajectories form a homogeneous
Markov chain. All rows at observations in the image have the specified
fiber masses, even if that observation has initial probability zero. -/
theorem dynkin_fiber_markov_image (S : SourceMarkovProcess Ω E) (f : E → F)
    (h : ∀ x y, f x = f y → ∀ b,
      transitionRowMeasure S.transition x (f ⁻¹' {b}) = transitionRowMeasure S.transition y (f ⁻¹' {b})) :
    ∃ T : SourceMarkovProcess Ω F, T.measure = S.measure ∧
      T.trajectory = (fun ω n => f (S.trajectory ω n)) ∧
      ∀ x b, T.transition (f x) b = transitionRowMeasure S.transition x (f ⁻¹' {b}) := by
  classical
  let :=  S.probability
  let Qm (a : F) : Measure F := if ha : a ∈ Set.range f then
    (transitionRowMeasure S.transition (Classical.choose ha)).map f else Measure.dirac a
  let Q (a b : F) := Qm a {b}
  have mf : Measurable f := measurable_of_countable _
  have hq (x : E) (b : F) : transitionRowMeasure S.transition x (f ⁻¹' {b}) = Q (f x) b := by
    have hx : f x ∈ Set.range f := ⟨x,rfl⟩
    simp only [Q,Qm,dite_eq_left hx,Measure.map_apply mf (measurableSet_singleton b)]
    exact h _ _ (Classical.choose_spec hx).symm _
  have hprob (a : F) : IsProbabilityMeasure (Qm a) := by
    dsimp [Qm]
    split_ifs with ha
    · let :=  transitionRowMeasure_isProbability S.transition S.transition_row_sum (Classical.choose ha)
      exact Measure.isProbabilityMeasure_map_iff mf.aemeasurable |>.2 inferInstance
    · infer_instance
  let X (n : ℕ) (ω : Ω) := f (S.trajectory ω n)
  have hm (n : ℕ) : Measurable (X n) := mf.comp (sourceMarkovProcess_coordinate_measurable S n)
  let ν := S.measure.map (X 0)
  have pν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable |>.2 inferInstance
  let T := sourceMarkovProcess_of_markov_condition X hm S.measure S.probability
    (fun a => ν {a}) (probabilityMeasure_atom_sum _ pν) Q (fun a => probabilityMeasure_atom_sum _ (hprob a))
    (fun a => (Measure.map_apply (hm 0) (measurableSet_singleton a)).symm)
    (fun n a b hp => by rw [show S.measure {ω | (∀ j : Fin (n+1), X j.val ω = a j) ∧ X (n+1) ω = b} = _
                                from image_history_joint S f Q hq n a b]
                        exact ENNReal.mul_div_cancel_right hp (measure_ne_top _ _))
  exact ⟨T,rfl,rfl,fun x b => (hq x b).symm⟩

/-- The stronger hypothesis of equality of whole rows on each observation
fiber implies the criterion by evaluation at each target fiber. -/
theorem dynkin_equal_rows_markov_image (S : SourceMarkovProcess Ω E) (f : E → F)
    (h : ∀ x y, f x = f y → S.transition x = S.transition y) :
    ∃ T : SourceMarkovProcess Ω F, T.measure = S.measure ∧
      T.trajectory = (fun ω n => f (S.trajectory ω n)) ∧
      ∀ x b, T.transition (f x) b = transitionRowMeasure S.transition x (f ⁻¹' {b}) :=
  dynkin_fiber_markov_image S f fun x y hxy b => by
    simp only [transitionRowMeasure,h _ _ hxy]

end ProSto.Markov
