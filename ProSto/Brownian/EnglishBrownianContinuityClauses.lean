import ProSto.Brownian.BrownianSourceVectorFiltered
import ProSto.Brownian.BmFourierLaplaceFullSourceTheorem

/-! English387–394 omits the adjective continuous present in French401–407,
but refers to a theorem whose standing hypotheses explicitly include continuity
(English322–326, French331–335). Both readings must be distinguished. The bare
clauses below omit that standing hypothesis; the continuous companion retains
it. This definition is not a silent replacement of the theorem-context reading. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

structure IsEnglishFilteredBrownianBare {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  adapted : ∀ t, Measurable[F t] (B t)
  zero_ae : ∀ᵐ ω ∂P, B 0 ω = 0
  increment_law : ∀ s t, s < t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P
  increment_indep : ∀ s t, s < t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P

theorem englishFilteredBrownian_continuous_companion_iff
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ} :
    IsSourceFilteredBrownian d P F B ↔ IsEnglishFilteredBrownianBare d P F B ∧
      (∀ᵐ ω ∂P, Continuous (fun t => B t ω)) := by
  constructor
  · intro h
    exact ⟨⟨h.adapted,h.zero_ae,h.increment_law,h.increment_indep⟩,h.continuous_ae⟩
  · rintro ⟨h,hc⟩
    exact ⟨h.adapted,hc,h.zero_ae,h.increment_law,h.increment_indep⟩

def englishBrownianSingleSpike (a t : ℝ≥0) : Fin 1 → ℝ := if t = a then 1 else 0

theorem englishBrownianSingleSpike_not_continuous (a : ℝ≥0) :
    ¬ Continuous (fun t => englishBrownianSingleSpike a t) := by
  intro hc
  let u := fun n : ℕ => a + (((n+1 : ℕ) : ℝ≥0))⁻¹
  have hu : Filter.Tendsto u Filter.atTop (𝓝 a) := by
    have hh : Filter.Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ≥0))⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [add_zero] using tendsto_const_nhds.add hh
  have hne (n : ℕ) : u n ≠ a := by
    have hp : 0 < (((n+1 : ℕ) : ℝ≥0))⁻¹ := by positivity
    exact ne_of_gt (lt_add_of_pos_right a hp)
  have hh := ((continuous_apply (0 : Fin 1)).comp hc).tendsto a |>.comp hu
  have he : (fun n => englishBrownianSingleSpike a (u n) 0) = fun _ : ℕ => (0 : ℝ) := by
    funext n
    simp [englishBrownianSingleSpike,hne]
  change Tendsto (fun n => englishBrownianSingleSpike a (u n) 0) atTop
    (𝓝 (englishBrownianSingleSpike a a 0)) at hh
  rw [he] at hh
  have hv : englishBrownianSingleSpike a a 0 = (0 : ℝ) := tendsto_nhds_unique hh tendsto_const_nhds
  norm_num [englishBrownianSingleSpike] at hv
end ProSto.Brownian
