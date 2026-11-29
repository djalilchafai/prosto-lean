import ProSto.Brownian.SourceFilteredBrownian
import ProSto.Brownian.CoordinateBrownianMartingaleStep
import ProSto.Brownian.ConditionalProductMartingale
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The original filtered Brownian assumptions with arbitrary initial value,
as required in bmdm. No zero-start or Gaussian initial-value premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

structure IsSourceFilteredBrownianFromStart {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  adapted : ∀ t, Measurable[F t] (B t)
  continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)
  increment_law : ∀ s t, s < t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P
  increment_indep : ∀ s t, s < t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownianFromStart.increment_law_le
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P := by
  rcases hst.eq_or_lt with he | he
  · subst t
    constructor
    · simpa only [sub_self] using (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : Fin d → ℝ)) P)
    · simp [sourceBrownianGaussian_zero]
  · exact hB.increment_law s t he

theorem IsSourceFilteredBrownianFromStart.increment_indep_le
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P := by
  rcases hst.eq_or_lt with he | he
  · subst t
    simpa only [sub_self, MeasurableSpace.comap_const] using
      (indep_bot_left (m' := F s) (μ := P))
  · exact hB.increment_indep s t he

theorem IsSourceFilteredBrownianFromStart.coordinate_increment_law
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j : Fin d) :
    HasLaw (fun ω => B t ω j-B s ω j) (gaussianReal 0 (t-s)) P := by
  haveI : ∀ i : Fin d, IsProbabilityMeasure (gaussianReal 0 (t-s)) := fun _ => inferInstance
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (t-s)) j).hasLaw.comp
    (hB.increment_law_le s t hst)

theorem IsSourceFilteredBrownianFromStart.coordinate_increment_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) (j : Fin d) :
    MemLp (fun ω => B t ω j-B s ω j) 2 P :=
  (hB.coordinate_increment_law s t hst j).hasGaussianLaw.memLp_two

theorem IsSourceFilteredBrownianFromStart.coordinate_memLp_of_initial
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (h0 : MemLp (fun ω => B 0 ω j) 2 P) (t : ℝ≥0) :
    MemLp (fun ω => B t ω j) 2 P := by
  have h := (hB.coordinate_increment_memLp 0 t (show (0 : ℝ≥0) ≤ t from bot_le) j).add h0
  convert h using 1
  funext ω
  simp

theorem IsSourceFilteredBrownianFromStart.coordinate_integrable_of_initial
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (h0 : Integrable (fun ω => B 0 ω j) P) (t : ℝ≥0) :
    Integrable (fun ω => B t ω j) P := by
  have h := ((hB.coordinate_increment_memLp 0 t (show (0 : ℝ≥0) ≤ t from bot_le) j).integrable (by norm_num)).add h0
  convert h using 1
  funext ω
  simp

end ProSto.Brownian
