import ProSto.Martingales.ContinuousLocalCompactEvaluationLimit

/-! Closure of actual martingales under fixed-time L2 convergence, keeping
raw original-filtration adaptation explicit. No completed-filtration
replacement is made. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_L2_setIntegral_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (hl : Tendsto (fun n => eLpNorm (f n-g) 2 P) atTop (𝓝 0)) (E : Set Ω) :
    Tendsto (fun n => ∫ ω in E, f n ω ∂P) atTop (𝓝 (∫ ω in E, g ω ∂P)) := by
  have h1 : Tendsto (fun n => eLpNorm (f n-g) 1 (P.restrict E)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => zero_le)
    intro n
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hlin : Tendsto (fun n => ∫⁻ ω, ‖f n ω-g ω‖ₑ ∂P.restrict E) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (f n-g) 1 (P.restrict E)=
        ∫⁻ ω, ‖f n ω-g ω‖ₑ ∂P.restrict E :=
      eLpNorm_one_eq_lintegral_enorm (((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).restrict)
    simpa only [he] using h1
  exact tendsto_integral_of_L1 g hg.aestronglyMeasurable.restrict
    (Eventually.of_forall (fun n => ((hf n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn)) hlin

 theorem continuousLocal_martingale_of_fixedTime_L2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (R : ℝ≥0 → Ω → ℝ)
    (hX : ∀ n, Martingale (X n) F P) (hX2 : ∀ n t, MemLp (X n t) 2 P)
    (hr : StronglyAdapted F R) (hr2 : ∀ t, MemLp (R t) 2 P)
    (hl : ∀ t, Tendsto (fun n => eLpNorm (X n t-R t) 2 P) atTop (𝓝 0)) :
    Martingale R F P := by
  refine ⟨hr,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) ((hr2 t).integrable (by norm_num))
  · intro E _ _
    exact ((hr2 s).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn
  · intro E hE _
    have hs := continuousLocal_L2_setIntegral_limit P (fun n => X n s) (R s)
      (fun n => hX2 n s) (hr2 s) (hl s) E
    have ht := continuousLocal_L2_setIntegral_limit P (fun n => X n t) (R t)
      (fun n => hX2 n t) (hr2 t) (hl t) E
    have he : (fun n => ∫ ω in E, X n s ω ∂P)=(fun n => ∫ ω in E, X n t ω ∂P) :=
      funext (fun n => (hX n).setIntegral_eq hst hE)
    rw [he] at hs
    exact tendsto_nhds_unique hs ht
  · exact (hr s).aestronglyMeasurable

end
end ProSto.Martingales
