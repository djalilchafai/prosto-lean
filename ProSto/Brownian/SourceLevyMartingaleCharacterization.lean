import ProSto.Brownian.SourceLevyConditionedRestart
import ProSto.Brownian.SourceLevyVectorProjection
import ProSto.Brownian.BmFourierLaplaceSourceEventTests

/-! Lévy's characterization on the original filtered probability space, from
the coordinate and compensated-product martingale properties. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem levy_filtered_brownian_of_coordinate_martingales
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hm : ∀ i, Martingale (fun t ω => B t ω i) F P)
    (hprod : ∀ i j, Martingale (fun t ω => B t ω i*B t ω j-(t:ℝ)*(if i=j then 1 else 0)) F P) :
    IsSourceFilteredBrownianFromStart d P F B := by
  have ha (r) : Measurable[F r] (B r) := by
    letI : MeasurableSpace Ω := F r
    exact Measurable.of_eval (fun i => ((hm i).1 r).measurable)
  suffices h : ∀ s t : ℝ≥0, s<t → HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P ∧
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P from
    ⟨ha,hc,fun s t hst => (h s t hst).1,fun s t hst => (h s t hst).2⟩
  intro s t hst
  let D := fun ω => B t ω - B s ω
  have hD : Measurable D := ((ha t).mono (F.le t) le_rfl).sub ((ha s).mono (F.le s) le_rfl)
  apply source_law_independent_of_restricted_images P (F s) D hD _
  intro A hA
  by_cases hp : P A=0
  · rw [Measure.restrict_eq_zero.mpr hp, Measure.map_zero, hp, zero_smul]
  let Q := ProbabilityTheory.cond P A
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hp
  have hQ : Q.map D = sourceBrownianGaussian d (t-s) := by
    apply source_vector_law_eq_of_dot_laws
    intro u
    have hg : Continuous (sourceBrownianDot u) := by unfold sourceBrownianDot; fun_prop
    rw [Measure.map_map hg.measurable hD]
    by_cases hz : sourceBrownianFrequencySquare u = 0
    · have hu : u = 0 := by
        funext i
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin d) _ => sq_nonneg (u j))).mp hz i (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp h
      subst u
      rw [(sourceBrownianGaussian_dot_law 0 (t-s)).map_eq]
      simp [sourceBrownianDot,Function.comp_def,sourceBrownianFrequencySquare]
    have hpos := lt_of_le_of_ne (sourceBrownianFrequencySquare_nonneg u) (Ne.symm hz)
    obtain ⟨hY,hY2,hYsq⟩ := levy_project_coordinate_martingales hm hprod u
    have hcont := hc.mono fun ω hh => hg.comp hh
    have hl := levy_scalar_conditioned_increment hY hY2 hcont _ hpos hYsq s t hst A hA hp
    have he : (sourceBrownianDot u) ∘ D = fun ω => sourceBrownianDot u (B t ω)-sourceBrownianDot u (B s ω) := by
      funext ω; simp [sourceBrownianDot,D,mul_sub,Finset.sum_sub_distrib]
    rw [he]
    apply hl.map_eq.trans
    simpa only [NNReal.coe_sub hst.le,mul_comm] using (sourceBrownianGaussian_dot_law u (t-s)).map_eq.symm
  have h := congrArg (fun μ : Measure (Fin d → ℝ) => P A • μ) hQ
  change P A • (((P A)⁻¹ • P.restrict A).map D) = _ at h
  rw [Measure.map_smul _ hD.aemeasurable.restrict, smul_smul,
    ENNReal.mul_inv_cancel hp (measure_ne_top P A), one_smul] at h
  exact h

theorem levy_filtered_brownian_iff_coordinate_martingales
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (h0 : MemLp (B 0) 2 P) :
    IsSourceFilteredBrownianFromStart d P F B ↔
    (∀ i, Martingale (fun t ω => B t ω i) F P) ∧
    (∀ i j, Martingale (fun t ω => B t ω i*B t ω j-(t:ℝ)*(if i=j then 1 else 0)) F P) :=
  ⟨fun h => ⟨(bmdm_full_source_theorem h).1 (h0.integrable (by norm_num)),
      (bmdm_full_source_theorem h).2 h0⟩,
    fun h => levy_filtered_brownian_of_coordinate_martingales hc h.1 h.2⟩

theorem levy_standard_filtered_brownian_iff_coordinate_martingales
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsSourceFilteredBrownian d P F B ↔
    (∀ i, Martingale (fun t ω => B t ω i) F P) ∧
    (∀ i j, Martingale (fun t ω => B t ω i*B t ω j-(t:ℝ)*(if i=j then 1 else 0)) F P) := by
  have h2 : MemLp (B 0) 2 P := (memLp_const (0 : Fin d → ℝ)).ae_eq (h0.mono (fun ω h => h.symm))
  rw [← levy_filtered_brownian_iff_coordinate_martingales hc h2]
  exact ⟨fun h => ⟨h.adapted,h.continuous_ae,h.increment_law,h.increment_indep⟩,
    fun h => ⟨h.adapted,h.continuous_ae,h0,h.increment_law,h.increment_indep⟩⟩

end ProSto.Brownian
