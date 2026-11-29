import ProSto.Martingales.ContinuousLocalSourceDefinitions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A genuinely uniformly bounded continuous local martingale is a true
martingale. The proof uses its actual stopping-time localizers and dominated
limits of their set integrals; no Gaussian law or target convergence contract
is an input. Boundedness is a prerequisite-stage condition, not a restriction
of the full source SLLN still to be proved. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_bounded_integrable (hM : IsSourceContinuousLocalMartingale F P M)
    (K : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (t : ℝ≥0) : Integrable (M t) P := by
  apply (MemLp.of_bound ((hM.1 t).mono (F.le t)).aestronglyMeasurable K
    (hb.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω t)) : MemLp (M t) 1 P).integrable le_rfl

/-- The given localizing martingales converge in set integral to the actual
centered process, for every measurable event, by a derived uniform bound. -/
lemma continuousLocal_bounded_localized_integral_limit
    (K : ℝ)
    (hb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (L : SourceContinuousLocalizingSequence F P)
    (hL : ∀ n, Martingale (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) F P)
    (t : ℝ≥0) (E : Set Ω) :
    Tendsto (fun n => ∫ ω in E, stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) t ω ∂P)
      atTop (𝓝 (∫ ω in E, (M t ω-M 0 ω) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 2*K)
  · intro n
    exact (((hL n).stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable.restrict
  · exact integrable_const _
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs]
    unfold stoppedProcess
    dsimp only
    exact (abs_sub _ _).trans (by linarith [hω (min (t : WithTop ℝ≥0) (L.time n ω)).untopA,hω 0])
  · apply ae_restrict_of_ae
    filter_upwards [L.diverges_ae] with ω hω
    have he : (fun n => stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n) t ω)
        =ᶠ[atTop] (fun _ => M t ω-M 0 ω) := by
      filter_upwards [hω t] with n hn
      exact stoppedProcess_eq_of_le hn
    exact tendsto_const_nhds.congr' he.symm

/-- Uniformly bounded members of the full source class are genuine
martingales on the original filtration and probability space. -/
theorem continuousLocal_bounded_isMartingale (hM : IsSourceContinuousLocalMartingale F P M)
    (K : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) : Martingale M F P := by
  have hMc := hM
  obtain ⟨hm,hcont,L,hL⟩ := hMc
  have hi := continuousLocal_bounded_integrable hM K hb
  refine ⟨hm,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    have hs := continuousLocal_bounded_localized_integral_limit K hb L hL s E
    have ht := continuousLocal_bounded_localized_integral_limit K hb L hL t E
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
