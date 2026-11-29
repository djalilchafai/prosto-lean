import ProSto.Poisson.SourcePoissonCountAtDiscreteStopping
import ProSto.Poisson.PoissonDyadicClippedRange
import ProSto.Poisson.PoissonStoppedCountClippedLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Source `strong:markov:pp`: exact F_T-measurability of N_T. Bounded
clipped discrete approximations are F_s-measurable and converge from the
right on {T≤s}; the ambient definition at infinity is explicitly zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonStoppedCount_localized_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) (s : ℝ≥0) :
    Measurable[sourcePoissonIidPastSigma E s]
      (fun ω => if T ω ≤ (s : ℝ≥0∞) then sourcePoissonStoppedCount E T ω else 0) := by
  classical
  have hfn (n : ℕ) : Measurable[sourcePoissonIidPastSigma E s] (poissonStoppedCountApprox E T s n) := by
    have hs : IsStoppingTime (sourcePoissonNaturalFiltration E hE)
        (fun ω => min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞)) :=
      (poissonStoppingDyadic_isStoppingTime (sourcePoissonNaturalFiltration E hE) T hT n).min_const s
    have hm := sourcePoisson_count_at_countable_bounded_stop_measurable E hE _ hs s
      (fun _ => min_le_right _ _) (poissonStoppingDyadic_clipped_countable_range T n s)
    exact hm.ite (hT s) measurable_const
  let : MeasurableSpace Ω := sourcePoissonIidPastSigma E s
  exact measurable_of_tendsto_metrizable hfn
    (tendsto_pi_nhds.mpr fun ω => poissonStoppedCountApprox_tendsto E T s ω)

theorem sourcePoissonStoppedCount_stopping_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T) :
    Measurable[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT]
      (sourcePoissonStoppedCount E T) := by
  classical
  intro D hD
  refine ⟨hD.preimage (measurable_sourcePoissonStoppedCount E hE T hT.measurable'), fun s => ?_⟩
  let W := fun ω => if T ω ≤ (s : ℝ≥0∞) then sourcePoissonStoppedCount E T ω else 0
  have hW : Measurable[sourcePoissonIidPastSigma E s] W :=
    sourcePoissonStoppedCount_localized_measurable E hE T hT s
  have he : (sourcePoissonStoppedCount E T ⁻¹' D) ∩ {ω | T ω ≤ (s : ℝ≥0∞)} =
      (W ⁻¹' D) ∩ {ω | T ω ≤ (s : ℝ≥0∞)} := by
    ext ω
    by_cases hω : T ω ≤ (s : ℝ≥0∞) <;> simp [W, hω]
  rw [he]
  exact (hD.preimage hW).inter (hT s)

end ProSto.Poisson
