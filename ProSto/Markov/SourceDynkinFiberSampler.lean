import ProSto.Markov.SourceDynkinFiberCriterion
import ProSto.Markov.SourceConditionalIteratedTransition
import ProSto.Markov.SourceIterativePathSimulation

/-! The row sampler and transition display of the French Dynkin remark.
Ordinary conditioning on the original law requires a positive initial atom. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
noncomputable section
namespace ProSto.Markov

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSingletonClass E] [MeasurableSingletonClass F] [Countable E] [Countable F]

private theorem fiber_mass_tsum (K : E → E → ℝ≥0∞) (x : E) (f : E → F) (b : F) :
    transitionRowMeasure K x (f ⁻¹' {b}) = ∑' y : ↥(f ⁻¹' {b}), K x y := by
  classical
  let B := f ⁻¹' {b}
  have hB := (Set.to_countable B).measurableSet
  rw [transitionRowMeasure,Measure.sum_apply _ hB,tsum_subtype]
  apply tsum_congr
  intro y
  change (K x y • Measure.dirac y) B = B.indicator (K x) y
  by_cases h : y ∈ B <;> simp [Measure.smul_apply,Measure.dirac_apply,h,Set.indicator]

/-- A single jointly measurable row sampler depending on the current state
only through its image. The equality of update formulas holds pathwise. -/
theorem dynkin_fiber_sampler (S : SourceMarkovProcess Ω E) (f : E → F)
    (h : ∀ x y, f x = f y → S.transition x = S.transition y) :
    ∃ (g : E × ↑unitInterval → E) (r : F × ↑unitInterval → E),
      Measurable g ∧ Measurable r ∧ (∀ x u, g (x,u) = r (f x,u)) ∧
      (∀ x, (volume : Measure ↑unitInterval).map (fun u => g (x,u)) =
        transitionRowMeasure S.transition x) ∧
      ∀ (X : ℕ → E) (u : ℕ → ↑unitInterval), (∀ n, X (n+1) = g (X n,u (n+1))) →
        ∀ n, f (X (n+1)) = f (g (X n,u (n+1))) ∧
          f (X (n+1)) = f (r (f (X n),u (n+1))) := by
  classical
  let := S.probability
  let default := Classical.choice ((nonempty_of_isProbabilityMeasure S.measure).map (fun ω => S.trajectory ω 0))
  let repr (a : F) := if ha : a ∈ range f then Classical.choose ha else default
  let sample := constructCmTransitionSamplerOnE S.transition S.transition_row_sum default
  let g := fun z : E × ↑unitInterval => sample z.1 z.2
  let r := fun z : F × ↑unitInterval => sample (repr z.1) z.2
  have mg : Measurable g := measurable_constructCmTransitionSamplerOnE_joint _ _ _
  have eqv (x : E) (u : ↑unitInterval) : g (x,u) = r (f x,u) := by
    have hx : f x ∈ range f := ⟨x,rfl⟩
    have hrow : S.transition x = S.transition (repr (f x)) := h _ _ (by simp [repr,hx,Classical.choose_spec hx])
    change constructCmInitialSamplerOnE (S.transition x) (S.transition_row_sum x) default u =
      constructCmInitialSamplerOnE (S.transition (repr (f x))) (S.transition_row_sum _) default u
    congr 1
  refine ⟨g,r,mg,mg.comp (((measurable_of_countable repr).comp measurable_fst).prodMk measurable_snd),
    eqv,fun x => constructCmTransitionSamplerOnE_map_law _ _ _ x,?_⟩
  intro X u hrec n
  exact ⟨congrArg f (hrec n),congrArg f ((hrec n).trans (eqv _ _))⟩

/-- The row mass and sampler formulas hold at every state. The equality with
ordinary event conditioning holds on every positive initial observation. -/
theorem dynkin_observed_transition_display (S : SourceMarkovProcess Ω E) (f : E → F)
    (h : ∀ x y, f x = f y → S.transition x = S.transition y) :
    ∃ (T : SourceMarkovProcess Ω F) (g : E × ↑unitInterval → E) (r : F × ↑unitInterval → E),
      T.measure = S.measure ∧ T.trajectory = (fun ω n => f (S.trajectory ω n)) ∧
      Measurable g ∧ Measurable r ∧ (∀ x u, g (x,u) = r (f x,u)) ∧
      ∀ x b, T.transition (f x) b = transitionRowMeasure S.transition x (f ⁻¹' {b}) ∧
        T.transition (f x) b = volume {u : ↑unitInterval | f (r (f x,u)) = b} ∧
        T.transition (f x) b = ∑' y : ↥(f ⁻¹' {b}), volume {u : ↑unitInterval | g (x,u) = y.val} ∧
        (S.measure {ω | f (S.trajectory ω 0) = f x} ≠ 0 →
          S.measure[{ω | f (S.trajectory ω 1) = b} | {ω | f (S.trajectory ω 0) = f x}] = T.transition (f x) b) := by
  classical
  obtain ⟨T,hP,hT,hQ⟩ := dynkin_equal_rows_markov_image S f h
  obtain ⟨g,r,mg,mr,he,hl,_⟩ := dynkin_fiber_sampler S f h
  refine ⟨T,g,r,hP,hT,mg,mr,he,?_⟩
  intro x b
  have mrow : Measurable (fun u : ↑unitInterval => g (x,u)) := mg.comp (measurable_const.prodMk measurable_id)
  have hb := (Set.to_countable (f ⁻¹' {b})).measurableSet
  have hnum (y : E) : volume {u : ↑unitInterval | g (x,u) = y} = S.transition x y := by
    rw [←source_transitionRowMeasure_singleton S.transition x y,←hl,Measure.map_apply mrow (measurableSet_singleton _)]
    rfl
  refine ⟨hQ x b,?_,?_,?_⟩
  · rw [hQ,←hl,Measure.map_apply mrow hb]
    congr 1
    ext u
    change f (g (x,u)) = b ↔ f (r (f x,u)) = b
    rw [he]
  · rw [hQ,fiber_mass_tsum]
    exact tsum_congr (fun y => (hnum y.val).symm)
  · intro hp
    have hinit : T.initialLaw (f x) ≠ 0 := by rw [←T.initial_atom,hP,hT]; exact hp
    have hc := source_conditional_transition_singleton T 1 (f x) b hinit
    rw [(iteratedTransitionKernel_zero_one T _ _).1,hP,hT] at hc
    exact hc

/-- With initial mass zero the event-conditioned measure has the Mathlib
zero value, although an absorbing row there equals one. -/
theorem dynkin_event_conditioning_null_counterexample :
    ∃ S : SourceMarkovProcess (ℕ → Fin 2) (Fin 2), S.initialLaw 1 = 0 ∧ S.transition 1 1 = 1 ∧
      S.measure[{ω | S.trajectory ω 1 = 1} | {ω | S.trajectory ω 0 = 1}] = 0 := by
  let ν (x : Fin 2) : ℝ≥0∞ := if x = 0 then 1 else 0
  let K (x y : Fin 2) : ℝ≥0∞ := if x=y then 1 else 0
  obtain ⟨S,hν,hK,_⟩ := sourceMarkov_initial_kernel_exists_unique_law (Ω := ℕ → Fin 2)
    ν (by simp [ν]) K (fun x => by simp [K])
  have hv : S.initialLaw 1 = 0 := by simp [hν,ν]
  have hA : S.measure {ω | S.trajectory ω 0 = 1} = 0 := (S.initial_atom _).trans hv
  let A := {ω | S.trajectory ω 0 = 1}
  let B := {ω | S.trajectory ω 1 = 1}
  have hm : MeasurableSet A := (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton _)
  have hi : S.measure (A ∩ B) = 0 := measure_mono_null inter_subset_left hA
  refine ⟨S,hv,by simp [hK,K],?_⟩
  change S.measure[B | A] = 0
  rw [cond_apply hm,hi,mul_zero]

end ProSto.Markov
