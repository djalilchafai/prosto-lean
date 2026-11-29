import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Basic

/-! Literal filtered R^d Brownian definition from ch-brownien.tex:401–408,
using bmfourierlaplace(ii), 338–340: adapted, almost-surely continuous, starts
at zero, with each Gaussian increment independent of the supplied past.
The diagonal vector Gaussian is the finite product of centered scalar normals.
Neither whole-path weak Markov laws nor independence are premises. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def sourceBrownianGaussian (d : ℕ) (t : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 t)

theorem sourceBrownianGaussian_zero (d : ℕ) :
    sourceBrownianGaussian d 0 = Measure.dirac (0 : Fin d → ℝ) := by
  classical
  apply Measure.pi_eq
  intro D hD
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hD)]
  simp_rw [gaussianReal_zero_var, Measure.dirac_apply' _ (hD _)]
  simp [Set.indicator, Set.mem_pi, Fintype.prod_boole]

structure IsSourceFilteredBrownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  adapted : ∀ t, Measurable[F t] (B t)
  continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)
  zero_ae : ∀ᵐ ω ∂P, B 0 ω = 0
  increment_law : ∀ s t, s < t →
    HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P
  increment_indep : ∀ s t, s < t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownian.increment_law_le
    (hB : IsSourceFilteredBrownian d P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun ω => B t ω-B s ω) = sourceBrownianGaussian d (t-s) := by
  rcases hst.eq_or_lt with he | he
  · subst t
    simp only [sub_self, tsub_self, Measure.map_const, measure_univ, one_smul,
      sourceBrownianGaussian_zero]
  · exact (hB.increment_law s t he).map_eq

theorem IsSourceFilteredBrownian.increment_indep_le
    (hB : IsSourceFilteredBrownian d P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P := by
  rcases hst.eq_or_lt with he | he
  · subst t
    simpa only [sub_self, MeasurableSpace.comap_const] using
      (indep_bot_left (m' := F s) (μ := P))
  · exact hB.increment_indep s t he

end ProSto.Brownian
