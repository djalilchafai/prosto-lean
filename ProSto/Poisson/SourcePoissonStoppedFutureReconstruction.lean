import ProSto.Poisson.SourcePoissonStoppedPath
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonConditionedFuture

/-! Source `strong:markov:pp`: on every finite stopping event the original
future path is reconstructed from its increment path and its actual count.
The needed path monotonicity is derived from original exponential waits. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_stopped_future_reconstruction_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, T ω < ∞ → sourcePoissonStoppedFuture E T ω =
      sourcePoissonAddStart (sourcePoissonStoppedCount E T ω) (sourcePoissonStoppedShift E T ω) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
  intro hfin
  funext t
  have hle : sourcePoissonIidPath E ω (T ω).toNNReal ≤
      sourcePoissonIidPath E ω ((T ω).toNNReal+t) :=
    sourcePoissonCount_mono (fun k => E k ω) _ _ (T ω).toNNReal.prop
      (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_right t.prop) hω.1 hω.2
  simp only [sourcePoissonStoppedFuture, sourcePoissonStoppedCount, sourcePoissonStoppedShift,
    sourcePoissonAddStart, ite_eq_right hfin.ne]
  exact (Nat.add_sub_of_le hle).symm

end ProSto.Poisson
