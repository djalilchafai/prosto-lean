import ProSto.Poisson.SourcePoissonStoppedFutureReconstruction
import ProSto.Poisson.SourcePoissonResidualPath

/-! Source `strong:markov:pp`: the actual shifted path inherits the genuine
positive nonexplosive counting-clock structure on every finite stopped path.
This supplements the whole cylinder law with a simultaneous all-time identity. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonStoppedResidual {Ω : Type*} (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (ω : Ω) : ℕ → ℝ :=
  if T ω = ∞ then fun _ => 0 else sourcePoissonResidual (fun k => E k ω)
    (sourcePoissonStoppedCount E T ω) (T ω).toNNReal

theorem sourcePoisson_stopped_residual_path_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, T ω < ∞ →
      (∀ i, 0 < sourcePoissonStoppedResidual E T ω i) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (sourcePoissonStoppedResidual E T ω) n) ∧
      sourcePoissonStoppedShift E T ω = sourcePoissonPath (sourcePoissonStoppedResidual E T ω) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
  intro hf
  have hres := sourcePoissonResidual_good (fun k => E k ω) (T ω).toNNReal (T ω).toNNReal.prop
    hω.1 hω.2 (sourcePoissonCount (fun k => E k ω) (T ω).toNNReal) rfl
  simp only [sourcePoissonStoppedResidual, sourcePoissonStoppedCount, ite_eq_right hf.ne,
    sourcePoissonIidPath, sourcePoissonPath]
  refine ⟨hres.1, hres.2, ?_⟩
  funext t
  simp only [sourcePoissonStoppedShift, sourcePoissonStoppedFuture, sourcePoissonStoppedCount,
    ite_eq_right hf.ne, sourcePoissonIidPath, sourcePoissonPath]
  exact (sourcePoissonResidual_count_shift (fun k => E k ω) (T ω).toNNReal t
    (T ω).toNNReal.prop t.prop hω.1 hω.2).symm

end ProSto.Poisson
