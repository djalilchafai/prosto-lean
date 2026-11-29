import ProSto.Brownian.BrownianCompletedScalarStrongMarkov
import ProSto.Brownian.BrownianRandomPathEvaluation

/-! The source's pair (T,B*) has the same law as (T,-B*) at finite stopping
times, with measurability and independence derived from accepted strong Markov. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

lemma brownian_stopping_time_measurable_in_source_sigma {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    Measurable[sourcePoissonStoppingSigma F T hT] T := by
  apply measurable_of_Iic
  intro r
  by_cases hr : r = ∞
  · subst r
    have he : T ⁻¹' Iic (∞ : ℝ≥0∞) = univ := by ext ω; simp
    rw [he]
    exact MeasurableSet.univ
  lift r to ℝ≥0 using hr with q
  refine ⟨measurableSet_le hT.measurable' measurable_const, ?_⟩
  intro t
  have he : (T ⁻¹' Iic (q : ℝ≥0∞)) ∩ {ω | T ω ≤ (t : ℝ≥0∞)} =
      {ω | T ω ≤ ((min q t : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq,
      ENNReal.coe_min, le_min_iff]
  rw [he]
  exact F.mono (min_le_right q t) _ (hT (min q t))

def scalarBrownianStoppedShift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0) : ℝ :=
  sourceBrownianStoppedShift (fun r ω (_ : Fin 1) => B r ω) T ω t 0

/-- Actual stopped scalar shift is symmetric jointly with the stopping time.
This is the printed strong-Markov/symmetric-increments step of reflection. -/
theorem scalarBrownian_finite_stopped_pair_symmetry {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (T : Ω → ℝ≥0∞)
    (hT : IsStoppingTime (brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)) T)
    (hf : ∀ᵐ ω ∂P, T ω < ∞) :
    AEMeasurable (scalarBrownianStoppedShift B T) P ∧
    (∀ᵐ ω ∂P, Continuous (scalarBrownianStoppedShift B T ω)) ∧
    P.map (fun ω => (T ω, scalarBrownianStoppedShift B T ω)) =
      P.map (fun ω => (T ω, fun r => -scalarBrownianStoppedShift B T ω r)) := by
  let F := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)
  let V : ℝ≥0 → Ω → Fin 1 → ℝ := fun r ω _ => B r ω
  let S := sourceBrownianStoppedShift V T
  let Y := scalarBrownianStoppedShift B T
  let e : (ℝ≥0 → Fin 1 → ℝ) → ℝ≥0 → ℝ := fun p r => p r 0
  have he : Measurable e := Measurable.of_eval fun r =>
    (measurable_pi_apply 0).comp (measurable_pi_apply r)
  have hmV : Measurable (fun ω r => V r ω) :=
    Measurable.of_eval (fun r => Measurable.of_eval (fun _ => hm r))
  have hmB : Measurable (fun ω r => B r ω) := Measurable.of_eval hm
  have hE : {ω | T ω < ∞} =ᵐ[P] univ := by
    filter_upwards [hf] with ω hω
    simp only [mem_univ, eq_true, hω]
  have hp : P {ω | T ω < ∞} = 1 := by rw [measure_congr hE, measure_univ]
  have hcond : cond P {ω | T ω < ∞} = P := by
    simp only [ProbabilityTheory.cond, hp, inv_one, one_smul, Measure.restrict_congr_set hE, Measure.restrict_univ]
  have hstrong := bm_strong_markov_ae_companion 1 P F V
    (scalarBrownian_finOne_completed_filtered hB hm) T hT (by rw [hp]; exact zero_lt_one)
  rw [hcond] at hstrong
  have hmS : AEMeasurable S P := hstrong.2.2.2.1.aemeasurable
  have hmY : AEMeasurable Y P := he.comp_aemeasurable hmS
  have hTsource := brownian_stopping_time_measurable_in_source_sigma F T hT
  have hIndepST : IndepFun S T P := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right hstrong.2.2.2.2.1 hTsource.comap_le)
  have hI : IndepFun T Y P := (hIndepST.comp he measurable_id).symm
  have hYlaw : P.map Y = P.map (fun ω r => B r ω) := by
    have hh := congrArg (fun μ => μ.map e) hstrong.2.2.2.1.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hmS,
      Measure.map_map he hmV] at hh
    exact hh
  have hneg : Measurable (fun p : ℝ≥0 → ℝ => fun r => -p r) :=
    Measurable.of_eval (fun r => (measurable_pi_apply r).neg)
  have hmneg := hneg.comp_aemeasurable hmY
  have hsy : P.map Y = P.map (fun ω r => -Y ω r) := by
    calc
      P.map Y = P.map (fun ω r => B r ω) := hYlaw
      _ = P.map (fun ω r => -B r ω) :=
        brownian_pathMap_law_eq hB hB.neg hm (fun r => (hm r).neg)
      _ = (P.map (fun ω r => B r ω)).map (fun p r => -p r) :=
        (Measure.map_map hneg hmB).symm
      _ = (P.map Y).map (fun p r => -p r) := by rw [hYlaw]
      _ = P.map (fun ω r => -Y ω r) :=
        AEMeasurable.map_map_of_aemeasurable hneg.aemeasurable hmY
  have hIneg : IndepFun T (fun ω r => -Y ω r) P := hI.comp measurable_id hneg
  refine ⟨hmY, ?_, ?_⟩
  · filter_upwards [hstrong.2.2.2.2.2.2.1] with ω hω
    exact (continuous_apply 0).comp hω
  · change P.map (fun ω => (T ω, Y ω)) = P.map (fun ω => (T ω, fun r => -Y ω r))
    have h1 : P.map (fun ω => (T ω, Y ω)) = (P.map T).prod (P.map Y) :=
      IndepFun.map_prod_eq_prod_map_map (f := T) (g := Y) hT.measurable'.aemeasurable hmY hI
    have h2 : P.map (fun ω => (T ω, fun r => -Y ω r)) =
        (P.map T).prod (P.map (fun ω r => -Y ω r)) :=
      IndepFun.map_prod_eq_prod_map_map (f := T) (g := fun ω r => -Y ω r)
        hT.measurable'.aemeasurable hmneg hIneg
    exact h1.trans ((congrArg (fun ν => (P.map T).prod ν) hsy).trans h2.symm)
end ProSto.Brownian
