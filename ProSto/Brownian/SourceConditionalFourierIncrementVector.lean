import ProSto.Brownian.SourceFrenchBrownianFourierCharacterization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! The tower argument of `ch-brownien.tex`, lines 385–387, for the joint law
of successive increments under the conditional Fourier hypothesis. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- Peel the latest event off a finite rectangle by first conditioning at its
left endpoint and then applying the tower property at the initial time. -/
private theorem conditional_rectangle_tower
    {Ω I : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder I]
    (P : Measure Ω) [IsProbabilityMeasure P] (m₀ : MeasurableSpace Ω)
    (m : I → MeasurableSpace Ω) (hm₀ : m₀ ≤ mΩ) (hm : ∀ i, m i ≤ mΩ)
    (hm₀i : ∀ i, m₀ ≤ m i) (E : I → Set Ω) (hE : ∀ i, MeasurableSet[mΩ] (E i))
    (hpast : ∀ i j, j < i → MeasurableSet[m i] (E j))
    (hcond : ∀ i, P[(E i).indicator (1 : Ω → ℝ) | m i] =ᵐ[P]
      fun _ => P.real (E i)) (S : Finset I) :
    P[(⋂ i ∈ S, E i).indicator (1 : Ω → ℝ) | m₀] =ᵐ[P]
      fun _ => ∏ i ∈ S, P.real (E i) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, indicator_univ, Finset.prod_empty]
    exact Filter.EventuallyEq.of_eq (condExp_const hm₀ (1 : ℝ))
  | insert i S hi ih =>
    let A := ⋂ j ∈ S, E j
    let f := (E i).indicator (1 : Ω → ℝ)
    have hA : MeasurableSet[m i] A :=
      MeasurableSet.biInter S.countable_toSet fun j hj => hpast i j (hi j hj)
    have hnot : i ∉ S := fun h => lt_irrefl i (hi i h)
    have he : (⋂ j ∈ insert i S, E j) = A ∩ E i := by ext ω; simp [A, and_comm]
    have hmid : P[A.indicator f | m i] =ᵐ[P]
        P.real (E i) • A.indicator (1 : Ω → ℝ) := by
      have hpull : P[A.indicator f | m i] =ᵐ[P] A.indicator P[f | m i] := condExp_indicator (μ := P) ((integrable_const (1 : ℝ)).indicator (hE i)) hA
      filter_upwards [hpull, hcond i] with ω hp hc
      rw [hp]
      by_cases ha : ω ∈ A
      · simpa [ha, f] using hc
      · simp [ha]
    rw [he, ← Set.indicator_indicator, Finset.prod_insert hnot]
    calc
      _ =ᵐ[P] P[P[A.indicator f | m i] | m₀] :=
        (condExp_condExp_of_le (hm₀i i) (hm i)).symm
      _ =ᵐ[P] _ := condExp_congr_ae hmid
      _ =ᵐ[P] _ := condExp_smul (P.real (E i)) (A.indicator (1 : Ω → ℝ)) m₀
      _ =ᵐ[P] _ := by filter_upwards [ih] with ω hω; exact congrArg (P.real (E i) * ·) hω

/-- The conditional Fourier identity gives the joint product Gaussian law of
the increment vector on the original space for every strict finite grid. -/
theorem conditional_fourier_increment_vector_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (ha : ∀ t, Measurable[F t] (B t))
    (hFourier : sourceBrownianConditionalFourierCondition P F B)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : StrictMono u) :
    HasLaw (fun ω (i : Fin n) => B (u i.succ) ω - B (u i.castSucc) ω)
      (Measure.pi fun i : Fin n => sourceBrownianGaussian d (u i.succ - u i.castSucc)) P := by
  classical
  let X := fun (i : Fin n) ω => B (u i.succ) ω - B (u i.castSucc) ω
  let ν := fun i : Fin n => sourceBrownianGaussian d (u i.succ - u i.castSucc)
  have hX (i : Fin n) : Measurable (X i) :=
    ((ha _).mono (F.le _) le_rfl).sub ((ha _).mono (F.le _) le_rfl)
  have hstep (i : Fin n) : HasLaw (X i) (ν i) P ∧
      Indep (MeasurableSpace.comap (X i) inferInstance) (F (u i.castSucc)) P := by
    apply (gaussian_increment_independent_iff_conditional_fourier P _ (F.le _) _ (hX i) _).mpr
    intro freq
    have ht := hu (Fin.castSucc_lt_succ (i := i))
    simpa only [X, NNReal.coe_sub ht.le] using hFourier _ _ ht freq
  have hv : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  refine ⟨hv.aemeasurable, (Measure.pi_eq ?_).symm⟩
  intro D hD
  let E := fun i : Fin n => X i ⁻¹' D i
  have hE (i) : MeasurableSet (E i) := hX i (hD i)
  have hpast (i j : Fin n) (hj : j < i) : MeasurableSet[F (u i.castSucc)] (E j) := by
    have hji : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hj)
    have hjc := (Fin.castSucc_le_succ j).trans hji
    exact (((ha _).mono (F.mono (hu.monotone hji)) le_rfl).sub
      ((ha _).mono (F.mono (hu.monotone hjc)) le_rfl)) (hD j)
  have hcond (i) : P[(E i).indicator (1 : Ω → ℝ) | F (u i.castSucc)] =ᵐ[P]
      fun _ => P.real (E i) := by
    have hEi : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (E i) :=
      (comap_measurable (X i)) (hD i)
    have hc := condExp_indep_eq (hX i).comap_le (F.le _)
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hEi) (hstep i).2
    change P[(E i).indicator (1 : Ω → ℝ) | F (u i.castSucc)] =ᵐ[P]
      fun _ => ∫ ω, (E i).indicator (1 : Ω → ℝ) ω ∂P at hc
    rwa [integral_indicator_one (hE i)] at hc
  have hrect := conditional_rectangle_tower P (F (u 0)) (fun i : Fin n => F (u i.castSucc))
    (F.le _) (fun i => F.le _) (fun i => F.mono (hu.monotone (Fin.zero_le _))) E hE hpast hcond Finset.univ
  have hme : MeasurableSet (⋂ i ∈ (Finset.univ : Finset (Fin n)), E i) :=
    MeasurableSet.biInter Finset.univ.countable_toSet fun i _ => hE i
  have hprob := integral_congr_ae hrect
  rw [integral_condExp (F.le _), integral_indicator_one hme, integral_const,
    probReal_univ, one_smul] at hprob
  have hpre : (fun ω i => X i ω) ⁻¹' univ.pi D = ⋂ i ∈ (Finset.univ : Finset (Fin n)), E i := by
    ext ω
    simp [E]
  change P.map (fun ω i => X i ω) (univ.pi D) = _
  rw [Measure.map_apply hv (MeasurableSet.univ_pi hD), hpre]
  have hmarg (i) : P (E i) = ν i (D i) := by
    rw [← (hstep i).1.map_eq, Measure.map_apply (hX i) (hD i)]
  rw [← Finset.prod_congr rfl (fun i _ => hmarg i)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun i _ => measure_ne_top P (E i))).mp
  simpa only [ENNReal.toReal_prod, Measure.real_def] using hprob

/-- With the path and initial-value assumptions of the source, the recovered
product laws imply Brownian motion for the original process. -/
theorem frenchBrownian_of_natural_conditional_fourier_by_tower
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hFourier : sourceBrownianConditionalFourierCondition P
      (Filtration.natural B (fun t => (hm t).stronglyMeasurable)) B) :
    IsFrenchSourceBrownian d P B := by
  let F := Filtration.natural B (fun t => (hm t).stronglyMeasurable)
  have ha (r : ℝ≥0) : Measurable[F r] (B r) :=
    (Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) r).measurable
  have hfiltered : IsSourceFilteredBrownianFromStart d P F B := by
    have hstep (s t : ℝ≥0) (hst : s < t) :=
      (gaussian_increment_independent_iff_conditional_fourier P (F s) (F.le s)
        (fun ω => B t ω - B s ω) ((hm t).sub (hm s)) (t-s)).mpr
        (fun freq => by simpa only [NNReal.coe_sub hst.le] using hFourier s t hst freq)
    exact ⟨ha, hc, fun s t hst => (hstep s t hst).1, fun s t hst => (hstep s t hst).2⟩
  apply (frenchBrownian_iff_finite_increment_condition hm hc).mpr
  refine ⟨?_, hfiltered.increment_law_le, ?_⟩
  · intro n u _ hu
    exact (iIndepFun_iff_hasLaw_pi_pi (fun i : Fin n =>
      hfiltered.increment_law_le _ _ (hu.monotone (Fin.castSucc_le_succ i)))).mpr
        (conditional_fourier_increment_vector_law P F B ha hFourier u hu)
  · intro n u
    have hi : IndepFun (fun _ : Ω => (0 : Fin d → ℝ))
        (fun ω (i : Fin n) => B (u i) ω - B 0 ω) P := indepFun_const_left _ _
    have he : (fun _ : Ω => (0 : Fin d → ℝ)) =ᵐ[P] B 0 := by
      filter_upwards [h0] with ω hω using hω.symm
    exact hi.congr he Filter.EventuallyEq.rfl

end ProSto.Brownian
