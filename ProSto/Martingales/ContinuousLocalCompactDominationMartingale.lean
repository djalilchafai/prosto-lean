import ProSto.Martingales.ContinuousLocalBoundedMartingale
import ProSto.Martingales.ContinuousLocalRawStoppingMartingale

/-! A continuous-local source process dominated on each compact time interval
by a genuine integrable random variable is a true martingale. All localized
limits follow from the actual source localizers and dominated convergence;
no stopped conditional identity or target martingale contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_compactly_dominated_integrable
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hdom : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ Z ω) (t : ℝ≥0) : Integrable (M t) P := by
  obtain ⟨Z,hZ,hb⟩ := hdom t
  exact hZ.mono' ((hM.1 t).mono (F.le t)).aestronglyMeasurable
    (hb.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω t le_rfl))

 theorem continuousLocal_dominated_localized_integral_limit
    (T : ℝ≥0) (Z : Ω → ℝ) (hZ : Integrable Z P)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ Z ω)
    (L : SourceContinuousLocalizingSequence F P)
    (hL : ∀ n, Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) F P)
    (t : ℝ≥0) (ht : t ≤ T) (E : Set Ω) :
    Tendsto (fun n => ∫ ω in E, stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) t ω ∂P)
      atTop (𝓝 (∫ ω in E, (M t ω-M 0 ω) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω => 2*Z ω)
  · intro n
    exact (((hL n).stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable.restrict
  · exact (hZ.const_mul 2).restrict
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs,continuousLocal_stopped_cap_value]
    have hfin : min (L.time n ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hcap : ENNReal.toNNReal (min (L.time n ω) (t : WithTop ℝ≥0)) ≤ t := by
      apply ENNReal.coe_le_coe.mp
      erw [ENNReal.coe_toNNReal hfin]
      exact min_le_right _ _
    change |M (ENNReal.toNNReal (min (L.time n ω) (t : WithTop ℝ≥0))) ω-M 0 ω| ≤ 2*Z ω
    exact (abs_sub _ _).trans (by linarith [hω _ (hcap.trans ht),hω 0 bot_le])
  · apply ae_restrict_of_ae
    filter_upwards [L.diverges_ae] with ω hω
    have he : (fun n => stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) t ω)
        =ᶠ[atTop] (fun _ => M t ω-M 0 ω) := by
      filter_upwards [hω t] with n hn
      exact stoppedProcess_eq_of_le hn
    exact tendsto_const_nhds.congr' he.symm

 theorem continuousLocal_compactly_dominated_isMartingale
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hdom : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, |M t ω| ≤ Z ω) : Martingale M F P := by
  obtain ⟨hm,hc,L,hL⟩ := hM
  have hi := continuousLocal_compactly_dominated_integrable ⟨hm,hc,L,hL⟩ hdom
  refine ⟨hm,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    obtain ⟨Z,hZ,hb⟩ := hdom t
    have hs := continuousLocal_dominated_localized_integral_limit t Z hZ hb L hL s hst E
    have ht := continuousLocal_dominated_localized_integral_limit t Z hZ hb L hL t le_rfl E
    have he : (fun n => ∫ ω in E, stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) s ω ∂P)=
        (fun n => ∫ ω in E, stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) t ω ∂P) :=
      funext (fun n => (hL n).setIntegral_eq hst hE)
    rw [he] at hs
    have hh := tendsto_nhds_unique hs ht
    rw [integral_sub (hi s).integrableOn (hi 0).integrableOn,
      integral_sub (hi t).integrableOn (hi 0).integrableOn] at hh
    linarith
  · exact (hm s).aestronglyMeasurable

end
end ProSto.Martingales
