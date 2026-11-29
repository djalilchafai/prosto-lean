import ProSto.Brownian.PreBrownianHilbertFiniteVectors
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Literal `premb` (1316–1419), indexed by [0,1]. The Hilbert space is
L² of Lebesgue measure restricted to [0,1]; the supplied source ingredients
are an orthonormal Hilbert basis and iid standard normal variables.
All three conclusions are assembled from constructed series/isometry and
indicator inner products. No continuity conclusion is asserted. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

abbrev SourcePreBrownianHilbert := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))

def preBrownianUnitIndicator (t : unitInterval) : SourcePreBrownianHilbert :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (t : ℝ)))
    (measure_ne_top _ _) (1 : ℝ)

theorem preBrownianUnitIndicator_inner (s t : unitInterval) :
    inner ℝ (preBrownianUnitIndicator s) (preBrownianUnitIndicator t) = min (s : ℝ) t := by
  rw [preBrownianUnitIndicator, preBrownianUnitIndicator,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  rw [measureReal_def, Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Icc)]
  simp only [Icc_inter_Icc, max_self]
  rw [min_eq_left ((min_le_left (s : ℝ) (t : ℝ)).trans s.2.2),
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min s.2.1 t.2.1)]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P)
    (e : HilbertBasis ℕ ℝ SourcePreBrownianHilbert) (hind : iIndepFun X P)

def sourcePreBrownian (t : unitInterval) : Ω → ℝ :=
  preBrownianHilbertVariable P X hX e hind (preBrownianUnitIndicator t)

/-- Full original premb, keeping its three separate conclusions explicit. -/
theorem premb_full_source_theorem :
    (∀ f : SourcePreBrownianHilbert,
      HasSum (fun n => inner ℝ f (e n) • preBrownianNormalLp P X hX n)
        (preBrownianHilbertIsometry P X hX e hind f)) ∧
    (∀ f : SourcePreBrownianHilbert,
      HasLaw (preBrownianHilbertVariable P X hX e hind f)
        (gaussianReal 0 (‖f‖₊^2)) P) ∧
    IsGaussianProcess (sourcePreBrownian P X hX e hind) P ∧
    (∀ t : unitInterval, P[sourcePreBrownian P X hX e hind t] = 0) ∧
    (∀ s t : unitInterval,
      covariance (sourcePreBrownian P X hX e hind s)
        (sourcePreBrownian P X hX e hind t) P = min (s : ℝ) t) ∧
    (∀ s t : unitInterval,
      (∫ ω, sourcePreBrownian P X hX e hind s ω * sourcePreBrownian P X hX e hind t ω ∂P) =
        min (s : ℝ) t) := by
  refine ⟨preBrownianHilbertSeries_hasSum P X hX e hind,
    preBrownianHilbertVariable_law P X hX e hind,
    preBrownianHilbertVariable_isGaussianProcess P X hX e hind preBrownianUnitIndicator,
    fun t => preBrownianHilbertVariable_integral P X hX e hind _, ?_, ?_⟩
  · intro s t
    exact (preBrownianHilbertVariable_covariance P X hX e hind _ _).trans
      (preBrownianUnitIndicator_inner s t)
  · intro s t
    have hs : MemLp (sourcePreBrownian P X hX e hind s) 2 P := Lp.memLp _
    have ht : MemLp (sourcePreBrownian P X hX e hind t) 2 P := Lp.memLp _
    have hc := preBrownianHilbertVariable_covariance P X hX e hind
      (preBrownianUnitIndicator s) (preBrownianUnitIndicator t)
    change covariance (sourcePreBrownian P X hX e hind s)
      (sourcePreBrownian P X hX e hind t) P = _ at hc
    rw [covariance_eq_sub hs ht] at hc
    simp only [sourcePreBrownian, preBrownianHilbertVariable_integral, zero_mul, sub_zero,
      Pi.mul_apply] at hc
    exact hc.trans (preBrownianUnitIndicator_inner s t)

end ProSto.Brownian
