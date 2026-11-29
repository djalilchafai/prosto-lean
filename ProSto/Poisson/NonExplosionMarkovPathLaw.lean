import ProSto.Poisson.NonExplosionInfiniteFinitePrefixLaplace
import ProSto.Markov.ConstructCmCountableStateRecurrence

/-!
# Embedded-chain path law for the non-explosion clock model

Sources: `ch-markov.tex:1075–1097` and `ch-poisson.tex:1430–1533`. The
countable-state inverse-CDF recursion on the canonical iid-uniform product
induces a measurable law on complete embedded paths. Its finite-prefix
cylinders are proved from the already formalized recursion theorem, and this
law can be used directly as `pathLaw` in the independent-clock construction.
This module adds no continuous-time trajectory or Markov-property premise.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

noncomputable section

namespace ProSto.Poisson

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The infinite E-valued embedded path produced by the source inverse-CDF
recursion on the canonical iid-uniform sequence. -/
def nonExplosionConstructCmPath
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (ω : Markov.UniformSequence) : ℕ → E :=
  Markov.constructCmEState ν hν P hP default ω

/-- Measurable complete-path map from the canonical uniform product. -/
theorem measurable_nonExplosionConstructCmPath
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) :
    Measurable (nonExplosionConstructCmPath ν hν P hP default) := by
  apply measurable_pi_iff.mpr
  intro k
  exact Markov.measurable_constructCmEState ν hν P hP default k

/-- The path-space probability law induced by the complete embedded
recurrence, rather than postulated through a Markov property. -/
noncomputable def nonExplosionConstructCmPathLaw
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) : Measure (ℕ → E) :=
  Measure.map (nonExplosionConstructCmPath ν hν P hP default)
    Markov.uniformSequenceMeasure

instance nonExplosionConstructCmPathLaw_isProbability
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) :
    IsProbabilityMeasure (nonExplosionConstructCmPathLaw ν hν P hP default) := by
  unfold nonExplosionConstructCmPathLaw
  infer_instance

/-- Prefix projection from a complete path to the source finite history. -/
def nonExplosionPathPrefixE (n : ℕ) (z : ℕ → E) : Fin (n + 1) → E :=
  fun i => z i.val

theorem measurable_nonExplosionPathPrefixE (n : ℕ) :
    Measurable (nonExplosionPathPrefixE (E := E) n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply i.val

/-- Every finite-prefix cylinder of the induced complete path law has the
source mass `ν(a₀) ∏ P(aᵢ,aᵢ₊₁)`. This is exactly the cylinder induction proved
for the canonical recursion in `construct-cm`. -/
theorem nonExplosionConstructCmPathLaw_prefix_cylinder
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) (a : Fin (n + 1) → E) :
    (nonExplosionConstructCmPathLaw ν hν P hP default).map
      (nonExplosionPathPrefixE (E := E) n) {a} =
      Markov.constructCmEFinitePathWeight ν P n a := by
  classical
  let path := nonExplosionConstructCmPath ν hν P hP default
  let pref := nonExplosionPathPrefixE (E := E) n
  have hPathMeas : Measurable path :=
    measurable_nonExplosionConstructCmPath ν hν P hP default
  have hPrefMeas : Measurable pref := measurable_nonExplosionPathPrefixE n
  have hHistoryMeas : Measurable
      (Markov.constructCmEHistory ν hν P hP default n) :=
    Markov.measurable_constructCmEHistory ν hν P hP default n
  have hMap : (Measure.map path Markov.uniformSequenceMeasure).map pref =
      Measure.map (Markov.constructCmEHistory ν hν P hP default n)
        Markov.uniformSequenceMeasure := by
    rw [Measure.map_map hPrefMeas hPathMeas]
    rfl
  rw [show nonExplosionConstructCmPathLaw ν hν P hP default =
      Measure.map path Markov.uniformSequenceMeasure by rfl, hMap]
  rw [Measure.map_apply hHistoryMeas (measurableSet_singleton a)]
  exact Markov.constructCmEHistory_singleton_probability ν hν P hP default n a

/-- The full finite-prefix pushforward measure is the discrete source path
law assembled from all its cylinder weights. Thus the cylinder theorem is an
equality of measures, not just a collection of unrelated formulas. -/
theorem nonExplosionConstructCmPathLaw_prefix_map_eq_sum
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (n : ℕ) :
    (nonExplosionConstructCmPathLaw ν hν P hP default).map
      (nonExplosionPathPrefixE (E := E) n) =
      Measure.sum (fun a : Fin (n + 1) → E =>
        Markov.constructCmEFinitePathWeight ν P n a • Measure.dirac a) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [nonExplosionConstructCmPathLaw_prefix_cylinder ν hν P hP default n a]
  rw [Measure.sum_apply _ (measurableSet_singleton a)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hba
    simp [hba]

/-- The actual embedded-chain path law discharges the arbitrary-`pathLaw`
interface of the infinite independent-clock model. In particular, its
finite-prefix transform is obtained from the proven chain construction and
clock-array calculation, with no Markov property assumed as a hypothesis. -/
theorem nonExplosionConstructCmPathLaw_finitePrefix_laplace
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (default : E) (rate : E → ℝ) (hrate : ∀ z, 0 < rate z)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    ∫⁻ ω, nonExplosionLaplaceWeight θ
      (nonExplosionPartialTime
        (fun k ω => nonExplosionInfiniteClockHolding ω k) n ω)
      ∂(nonExplosionInfiniteClockMeasure
        (nonExplosionConstructCmPathLaw ν hν P hP default) rate) =
    ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate
      (fun k ω => ω.1 k) n ω ∂(nonExplosionInfiniteClockMeasure
        (nonExplosionConstructCmPathLaw ν hν P hP default) rate) := by
  exact nonExplosionInfinite_finitePrefix_laplace
    (nonExplosionConstructCmPathLaw ν hν P hP default)
    rate hrate θ hθ n

end ProSto.Poisson
