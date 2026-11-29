import ProSto.Markov.SourceWeakMarkovComplete
import Mathlib.Probability.ConditionalProbability

/-! The finite-time slices in the strong Markov proof on lines 634–649 of
`ch-markov.tex`. The final factor can always be read under the restarted law.
For the literal event conditional under the original initial distribution, the
state must have positive initial mass. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]
variable (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)

/-- A stopped-past event restricted to a finite stopping fiber belongs to the
original past at that deterministic time. -/
theorem stoppingFiber_past_measurable (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (m : ℕ) : MeasurableSet[sourceMarkovProcessFiltration S m] (A ∩ {ω | T ω = m}) :=
  ((sourceMarkov_stopped_measurable_iff S T hT A).mp hA).2 m

omit [Countable E] [MeasurableSingletonClass E] in
private theorem stopped_shift_at (x : E) (ω : Ω) (m : ℕ) (ht : T ω = m) :
    sourceMarkovStoppedShift S T x ω = sourceMarkovTimeShift S m ω := by
  funext n
  simp [sourceMarkovStoppedShift, generalPathRandomTimeShift, sourceMarkovTimeShift, ht]

/-- All three successive equalities in the fixed-fiber calculation, for
any measurable future path event. The restarted factor works for every x,
including states of zero initial mass. -/
theorem stoppingFiber_factorization (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (m : ℕ) (x : E) (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    let F := (sourceMarkovTimeShift S m) ⁻¹' C
    let Fτ := (sourceMarkovStoppedShift S T x) ⁻¹' C
    let B := A ∩ {ω | T ω = m}
    let H := {ω | S.trajectory ω m = x}
    let Hτ := {ω | sourceMarkovStoppedShift S T x ω 0 = x}
    S.measure (Fτ ∩ B ∩ Hτ) = S.measure (F ∩ B ∩ H) ∧
    S.measure (F ∩ B ∩ H) = S.measure[F ∩ B | H] * S.measure H ∧
    S.measure[F ∩ B | H] * S.measure H =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C * S.measure (B ∩ Hτ) := by
  let B := A ∩ {ω | T ω = m}
  let H := {ω | S.trajectory ω m = x}
  let Hτ := {ω | sourceMarkovStoppedShift S T x ω 0 = x}
  let F := (sourceMarkovTimeShift S m) ⁻¹' C
  let Fτ := (sourceMarkovStoppedShift S T x) ⁻¹' C
  have := S.probability
  have hH : MeasurableSet H := sourceMarkovProcess_coordinate_measurable S m (measurableSet_singleton x)
  have hp (ω : Ω) (hw : ω ∈ B) := stopped_shift_at S T x ω m hw.2
  have hstate (ω : Ω) (hw : ω ∈ B) : ω ∈ Hτ ↔ ω ∈ H := by
    simp [Hτ, H, hp ω hw, sourceMarkovTimeShift]
  have hB : B ∩ Hτ = B ∩ H := by
    ext ω
    exact and_congr_right (hstate ω)
  have hfuture (ω : Ω) (hb : ω ∈ B) : ω ∈ Fτ ↔ ω ∈ F := by
    simp [Fτ, F, hp ω hb]
  have hF : Fτ ∩ B ∩ Hτ = F ∩ B ∩ H := by
    ext ω
    constructor <;> rintro ⟨⟨hf, hb⟩, hx⟩
    · exact ⟨⟨(hfuture ω hb).mp hf, hb⟩, (hstate ω hb).mp hx⟩
    · exact ⟨⟨(hfuture ω hb).mpr hf, hb⟩, (hstate ω hb).mpr hx⟩
  have den (D : Set Ω) : S.measure[D | H] * S.measure H = S.measure (D ∩ H) := by
    simpa only [Set.inter_comm H D] using cond_mul_eq_inter hH D S.measure
  refine ⟨congrArg S.measure hF, (den (F ∩ B)).symm, ?_⟩
  change S.measure[F ∩ B | H] * S.measure H = _ * S.measure (B ∩ Hτ)
  rw [hB]
  by_cases hzero : S.measure H = 0
  · have hz : S.measure (B ∩ H) = 0 := measure_mono_null Set.inter_subset_right hzero
    simp [hzero, hz]
  · have he := (sourceMarkov_weakMarkov S m x hzero).2.2.2.2.1 B
      (stoppingFiber_past_measurable S T hT A hA m) C hC
    change S.measure[F ∩ B | H] = _ * S.measure[B | H] at he
    rw [he, mul_assoc, den]

omit [Countable E] in
private theorem measurable_word (n : ℕ) (w : Fin (n + 1) → E) : MeasurableSet (pathHistoryCylinder n w) := by
  let C := pathHistoryCylinder n w
  change MeasurableSet C
  have eq : C = ⋂ i : Fin (n + 1), {p : ℕ → E | p i.val = w i} := by
    ext p
    simp [C, pathHistoryCylinder]
  rw [eq]
  exact MeasurableSet.iInter (fun i => measurable_pi_apply i.val (measurableSet_singleton _))

private theorem restart_eq_given_initial (x : E) (h0 : S.measure {ω | S.trajectory ω 0 = x} ≠ 0)
    (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C =
      S.measure[S.trajectory ⁻¹' C | {ω | S.trajectory ω 0 = x}] := by
  have hl := (sourceMarkov_weakMarkov S 0 x h0).2.2.1
  have hz : sourceMarkovTimeShift S 0 = S.trajectory := by
    funext ω i
    simp [sourceMarkovTimeShift]
  rw [hz] at hl
  rw [← hl, Measure.map_apply S.measurable_trajectory hC]
  rfl

/-- For every word (x₀,…,xₙ) the restart factor is also the probability
of this word under the original measure conditioned on X₀=x₀ when that
conditional probability is defined. -/
theorem stoppingFiber_word_display (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (m n : ℕ) (w : Fin (n + 1) → E) (h0 : S.measure {ω | S.trajectory ω 0 = w 0} ≠ 0) :
    let x := w 0
    let C := pathHistoryCylinder n w
    let F := (sourceMarkovTimeShift S m) ⁻¹' C
    let Fτ := (sourceMarkovStoppedShift S T x) ⁻¹' C
    let B := A ∩ {ω | T ω = m}
    let H := {ω | S.trajectory ω m = x}
    let Hτ := {ω | sourceMarkovStoppedShift S T x ω 0 = x}
    S.measure (Fτ ∩ B ∩ Hτ) = S.measure (F ∩ B ∩ H) ∧
    S.measure (F ∩ B ∩ H) = S.measure[F ∩ B | H] * S.measure H ∧
    S.measure[F ∩ B | H] * S.measure H =
      S.measure[S.trajectory ⁻¹' C | {ω | S.trajectory ω 0 = x}] * S.measure (B ∩ Hτ) := by
  let C := pathHistoryCylinder n w
  have hC := measurable_word n w
  have h := stoppingFiber_factorization S T hT A hA m (w 0) C hC
  have he := restart_eq_given_initial S (w 0) h0 C hC
  exact ⟨h.1, h.2.1, h.2.2.trans (congrArg (· * _) he)⟩

include hT in
private theorem sum_stopping_fibers (D : Set Ω) (hD : MeasurableSet D)
    (hfin : ∀ ω ∈ D, ∃ m : ℕ, T ω = m) :
    S.measure D = ∑' m : ℕ, S.measure (D ∩ {ω | T ω = m}) := by
  let side (m : ℕ) := D ∩ {ω | T ω = m}
  have cover : D = ⋃ m, side m := by
    ext ω
    simpa [side] using (and_iff_left_of_imp (hfin ω)).symm
  have disj : Pairwise (Function.onFun Disjoint side) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
  exact (congrArg S.measure cover).trans (measure_iUnion disj
    (fun m => hD.inter (measurableSet_generalPathStoppingFiber _ _ T hT m)))

/-- Summing the disjoint finite fibers gives the stopped-past event formula
before normalization. This includes endpoints of zero probability. -/
theorem stoppingFiber_sum_factorization (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (x : E) (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    let H := generalPathFiniteStoppedEndpoint S.trajectory T x
    let F := (sourceMarkovStoppedShift S T x) ⁻¹' C
    S.measure (F ∩ (A ∩ H)) =
      (∑' m : ℕ, S.measure ((F ∩ (A ∩ H)) ∩ {ω | T ω = m})) ∧
    S.measure (F ∩ (A ∩ H)) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C * S.measure (A ∩ H) := by
  let H := generalPathFiniteStoppedEndpoint S.trajectory T x
  let Hτ := {ω | sourceMarkovStoppedShift S T x ω 0 = x}
  let F := (sourceMarkovStoppedShift S T x) ⁻¹' C
  let D := A ∩ H
  have hD : MeasurableSet D := hT.measurableSpace_le _
    (measurableSet_generalPathStoppedAtEndpoint S.trajectory _ T hT A hA x)
  have hF : MeasurableSet F := measurable_generalPathRandomTimeShift _ _ T hT x hC
  have hfin (ω : Ω) (hw : ω ∈ D) : ∃ m : ℕ, T ω = m := by
    obtain ⟨m, hm, _⟩ := Set.mem_iUnion.mp hw.2
    exact ⟨m, hm⟩
  have sumL := sum_stopping_fibers S T hT (F ∩ D) (hF.inter hD) (fun ω hw => hfin ω hw.2)
  have sumR := sum_stopping_fibers S T hT D hD hfin
  refine ⟨sumL, sumL.trans ?_⟩
  rw [sumR, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  have eqD : (D ∩ {ω | T ω = m}) = (A ∩ {ω | T ω = m}) ∩ Hτ := by
    ext ω
    constructor
    · rintro ⟨⟨ha, hx⟩, hm⟩
      obtain ⟨k, hk, hkx⟩ := Set.mem_iUnion.mp hx
      have hkm : k = m := WithTop.coe_injective (hk.symm.trans hm)
      subst k
      exact ⟨⟨ha, hm⟩, by simpa [Hτ, stopped_shift_at S T x ω m hm, sourceMarkovTimeShift] using hkx⟩
    · rintro ⟨⟨ha, hm⟩, hx⟩
      refine ⟨⟨ha, Set.mem_iUnion.mpr ⟨m, hm, ?_⟩⟩, hm⟩
      simpa [Hτ, stopped_shift_at S T x ω m hm, sourceMarkovTimeShift] using hx
  have hs := stoppingFiber_factorization S T hT A hA m x C hC
  change S.measure ((F ∩ D) ∩ {ω | T ω = m}) = _ * S.measure (D ∩ {ω | T ω = m})
  rw [Set.inter_assoc, eqD, ← Set.inter_assoc]
  exact hs.1.trans (hs.2.1.trans hs.2.2)

/-- The word identity after summation with the literal original-space time-zero
conditional, under positive initial mass for the starting state. -/
theorem stoppingFiber_sum_word (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ) (w : Fin (n+1) → E) (h0 : S.measure {ω | S.trajectory ω 0 = w 0} ≠ 0) :
    let C := pathHistoryCylinder n w
    let H := generalPathFiniteStoppedEndpoint S.trajectory T (w 0)
    S.measure ((sourceMarkovStoppedShift S T (w 0)) ⁻¹' C ∩ (A ∩ H)) =
      S.measure[S.trajectory ⁻¹' C | {ω | S.trajectory ω 0 = w 0}] * S.measure (A ∩ H) := by
  let C := pathHistoryCylinder n w
  have hC := measurable_word n w
  have h := (stoppingFiber_sum_factorization S T hT A hA (w 0) C hC).2
  have he := restart_eq_given_initial S (w 0) h0 C hC
  exact h.trans (congrArg (· * _) he)

/-- Divide the summed identity by the mass of the finite-time endpoint. -/
theorem stoppingFiber_condition_by_division (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (x : E) (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    let H := generalPathFiniteStoppedEndpoint S.trajectory T x
    let F := (sourceMarkovStoppedShift S T x) ⁻¹' C
    S.measure[F ∩ A | H] = S.measure (F ∩ (A ∩ H)) / S.measure H ∧
    S.measure (F ∩ (A ∩ H)) / S.measure H =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C * S.measure[A | H] := by
  let H := generalPathFiniteStoppedEndpoint S.trajectory T x
  have hH : MeasurableSet H := hT.measurableSpace_le _
    (measurableSet_generalPathFiniteStoppedEndpoint S.trajectory _ T hT x)
  have ratio (B : Set Ω) : S.measure[B | H] = S.measure (B ∩ H) / S.measure H := by
    rw [cond_apply hH, Set.inter_comm H B, div_eq_mul_inv, mul_comm]
  have h := (stoppingFiber_sum_factorization S T hT A hA x C hC).2
  exact ⟨by simpa only [Set.inter_assoc] using ratio (_ ∩ A), by rw [h, ratio, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]⟩

include hT in
/-- Taking the sure past event in the conditional factorization gives the
whole path law on the original sample space. -/
theorem stoppingFiber_law_from_univ (x : E)
    (hp : S.measure (generalPathFiniteStoppedEndpoint S.trajectory T x) ≠ 0) :
    Measure.map (sourceMarkovStoppedShift S T x)
      S.measure[|generalPathFiniteStoppedEndpoint S.trajectory T x] =
        (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
  have := S.probability
  let H := generalPathFiniteStoppedEndpoint S.trajectory T x
  have hH : MeasurableSet H := hT.measurableSpace_le _
    (measurableSet_generalPathFiniteStoppedEndpoint S.trajectory _ T hT x)
  have hFull : S.measure[Set.univ | H] = 1 := by
    rw [cond_apply hH, Set.inter_univ, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  change S.measure[Set.univ | generalPathFiniteStoppedEndpoint S.trajectory T x] = 1 at hFull
  ext C hC
  rw [Measure.map_apply (measurable_generalPathRandomTimeShift _ _ T hT x) hC]
  have h := stoppingFiber_condition_by_division S T hT Set.univ MeasurableSet.univ x C hC
  simpa only [Set.inter_univ, hFull, mul_one] using h.1.trans h.2

end ProSto.Markov
