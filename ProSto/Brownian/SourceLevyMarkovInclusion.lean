import ProSto.Brownian.EnglishBrownianMarkovDefinitions
import ProSto.Brownian.EnglishBrownianInitialSourceResolution
import ProSto.Brownian.SourceGaussianInitialBrownian
import ProSto.Brownian.SourceFrenchBrownianIncrementLaw
import ProSto.Brownian.FrenchBrownianArbitraryInitialNaturalFiltration
import ProSto.Brownian.BmdmSourceConditionalMeans
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Process.Basic

/-! The Lévy-to-Markov inclusion in the chapter's opening diagram.
On the original probability space, the full natural past of a zero-start
process with independent increments gives the same bounded-test transition
as the current state. Stationarity and path continuity are unnecessary here. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

namespace ProSto.Brownian

private theorem future_increment_indep_history {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hm : ∀ u, Measurable (X u)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hi : HasIndepIncrements X P) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => X t ω - X s ω) (fun ω (u : Iic s) => X u ω) P := by
  classical
  apply IndepFun.indepFun_process ((hm t).sub (hm s)) (fun u : Iic s => hm u)
  intro I
  let u : ℕ → ℝ≥0
    | 0 => 0
    | k+1 => if h : k < I.card then (I.orderEmbOfFin rfl ⟨k,h⟩ : Iic s)
      else if k = I.card then s else t
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact zero_le
    | succ k =>
      by_cases hl : k+1 < I.card
      · have hk : k < I.card := by omega
        simp only [u,dite_eq_left hk,dite_eq_left hl]
        exact (I.orderEmbOfFin rfl).monotone (show (⟨k,hk⟩ : Fin _) ≤ ⟨k+1,hl⟩ from Nat.le_succ k)
      · by_cases hk : k < I.card
        · have he : k+1 = I.card := by omega
          simp only [u,dite_eq_left hk,dite_eq_right hl,ite_eq_left he]
          exact (I.orderEmbOfFin rfl ⟨k,hk⟩).property
        · simp only [u,dite_eq_right hk,dite_eq_right hl,ite_eq_right (show k+1 ≠ I.card by omega)]
          split_ifs <;> first | rfl | exact hst
  let D := fun k ω => X (u (k+1)) ω - X (u k) ω
  have hD (k : ℕ) : Measurable (D k) := (hm _).sub (hm _)
  have independent := (hi.nat hu).indepFun_finset {I.card+1} (Finset.range I.card)
    (by simp) hD
  let reconstruct (z : (Finset.range I.card) → Fin d → ℝ) (q : I) :=
    ∑ k : Fin ((I.orderIsoOfFin rfl).symm q).val.succ,
      z ⟨k.val,Finset.mem_range.mpr (lt_of_lt_of_le k.isLt ((I.orderIsoOfFin rfl).symm q).isLt)⟩
  have hr : Measurable reconstruct := Measurable.of_eval fun q =>
    Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)
  have pair := independent.comp (measurable_pi_apply ⟨I.card+1,by simp⟩) hr
  refine pair.congr ?_ ?_
  · exact Filter.Eventually.of_forall (fun ω => by simp [u,Function.comp_apply])
  · filter_upwards [h0] with ω hz
    funext q
    let j := (I.orderIsoOfFin rfl).symm q
    change (∑ k : Fin (j.val+1), (X (u (k.val+1)) ω - X (u k.val) ω)) = X q.val ω
    rw [Fin.sum_univ_eq_sum_range (fun k => X (u (k+1)) ω - X (u k) ω),
      Finset.sum_range_sub (fun k => X (u k) ω)]
    have hq : I.orderEmbOfFin rfl j = q.val :=
      congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply q)
    change X (if h : j.val < I.card then ((I.orderEmbOfFin rfl ⟨j.val,h⟩ : Iic s) : ℝ≥0)
      else if j.val = I.card then s else t) ω - X 0 ω = X q.val ω
    simp only [dite_eq_left j.isLt,hq,hz,sub_zero]

private theorem independent_sum_conditional_average
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H} {D : Ω → Fin d → ℝ}
    (hX : Measurable X) (hD : Measurable D) (hi : IndepFun X D P)
    (e : H → Fin d → ℝ) (he : Measurable e)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    P[(fun ω => f (e (X ω)+D ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => ∫ z, f (e (X ω)+z) ∂P.map D := by
  have : IsProbabilityMeasure (P.map D) := by
    exact (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hk := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P) hX hD
    (κ := Kernel.const H (P.map D)) (by
      rw [Measure.compProd_const]
      exact hi.map_prod_eq_prod_map_map hX.aemeasurable hD.aemeasurable)
  have hk' := ae_of_ae_map hX.aemeasurable hk
  have hi' : Integrable (fun ω => f (e (X ω)+D ω)) P := by
    apply Integrable.mono' (integrable_const C)
    · exact (hf.comp ((he.comp hX).add hD)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => hb _
  have hc := condExp_prod_ae_eq_integral_condDistrib hX hD.aemeasurable
    (f := fun p : H × (Fin d → ℝ) => f (e p.1+p.2))
    (hf.comp ((he.comp measurable_fst).add measurable_snd)).stronglyMeasurable hi'
  filter_upwards [hc,hk'] with ω hω hkω
  rw [hω]
  change (∫ z, f (e (X ω)+z) ∂condDistrib D X P (X ω)) = _
  rw [hkω]
  rfl

theorem source_independent_increments_natural_markov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hi : HasIndepIncrements B P) : SourceNaturalBoundedTestMarkov P B hm := by
  intro s t hst f hf C hb
  let X : Ω → Iic s → Fin d → ℝ := fun ω u => B u ω
  let D : Ω → Fin d → ℝ := fun ω => B t ω-B s ω
  let e : (Iic s → Fin d → ℝ) → Fin d → ℝ := fun p => p ⟨s,mem_Iic.mpr le_rfl⟩
  have hX : Measurable X := Measurable.of_eval fun u => hm u
  have hD : Measurable D := (hm t).sub (hm s)
  have hi' : IndepFun X D P := (future_increment_indep_history hm h0 hi hst).symm
  have h := independent_sum_conditional_average hX hD hi' e
    (measurable_pi_apply _) f hf C hb
  have he : (fun ω => f (e (X ω)+D ω))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    dsimp [e,X,D]
    abel
  rw [he] at h
  have hiS' : IndepFun (B s) D P :=
    hi.indepFun_eval_sub (s := s) (t := t) (r := 0) zero_le hst h0
  have hS := independent_sum_conditional_average (hm s) hD hiS'
    id measurable_id f hf C hb
  have heS : (fun ω => f (B s ω+D ω))=(fun ω => f (B t ω)) := by
    funext ω
    congr 1
    dsimp [D]
    abel
  change P[(fun ω => f (B s ω+D ω)) | sourceMarkovCurrentSigma B s] =ᵐ[P] _ at hS
  rw [heS] at hS
  rw [Filtration.natural_eq_comap]
  exact h.trans hS.symm

/-- Brownian motion with its usual zero start belongs to each labelled class
in the figure. Martingality is for the vector process in its natural filtration. -/
theorem source_brownian_class_inclusions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let F := Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)
    IsGaussianProcess B P ∧ Martingale B F P ∧ SourceNaturalBoundedTestMarkov P B hB.measurable ∧
      (∀ᵐ ω ∂P, Continuous (fun t => B t ω)) ∧
      ∀ (n : ℕ) (u : Fin (n+1) → ℝ≥0), Monotone u →
        HasLaw (fun ω (i : Fin n) => B (u i.succ) ω - B (u i.castSucc) ω)
          (Measure.pi (fun i => sourceBrownianGaussian d (u i.succ - u i.castSucc))) P := by
  intro F
  have hf := hB.isFrench_of_deterministic_initial 0 h0
  have hg0 := hB.center_isGaussianProcess.hasGaussianLaw_eval 0
  have hg : IsGaussianProcess B P := hf.isGaussianProcess_of_gaussian_initial (hg0.congr (by
    filter_upwards [h0] with ω hω
    simp [sourceCenteredProcess,hω]))
  refine ⟨hg,?_,source_independent_increments_natural_markov hB.measurable h0 hB.hasIndepIncrements,
    hB.continuous_ae, fun _ u hu => (hf.stationary_independent_increments u hu).2⟩
  refine ⟨Filtration.stronglyAdapted_natural _,?_⟩
  intro s t hst
  have hcoord (j : Fin d) : ∀ᵐ ω ∂P, P[B t | F s] ω j = B s ω j := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hc := L.comp_condExp_comm (m := F s) (hg.hasGaussianLaw_eval t).integrable
    have hM := hf.natural_fromStart.coordinate_martingale j
      (L.integrable_comp (hg.hasGaussianLaw_eval 0).integrable)
    exact hc.trans (hM.condExp_ae_eq hst)
  exact (ae_all_iff.mpr hcoord).mono (fun _ h => funext h)

end ProSto.Brownian
