import ProSto.Martingales.ContinuousLocalOriginalQVApproximation
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess
import ProSto.Martingales.ContinuousLocalPhysicalDyadicGrid

/-! Raw original-space clock values at the countable physical dyadic times.
The subsequences are derived from actual source-QV convergence in measure;
raw fixed-time adaptation is proved directly from finite quadratic sums. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_originalDyadicClockValue {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (u : ℕ → ℕ → ℕ → ℕ) (k i : ℕ) (ω : Ω) : ℝ :=
  (liminf (fun j => (continuousLocal_originalQVApprox M (continuousLocal_physicalDyadicTime k i)
    (u k i j) ω : EReal)) atTop).toReal

lemma continuousLocal_originalDyadicClockValue_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M)
    (u : ℕ → ℕ → ℕ → ℕ) (k i : ℕ) :
    StronglyMeasurable[F (continuousLocal_physicalDyadicTime k i)]
      (continuousLocal_originalDyadicClockValue M u k i) := by
  have hs (j : ℕ) := continuousLocal_originalQVApprox_stronglyMeasurable F M hm
    (continuousLocal_physicalDyadicTime k i) (u k i j)
  letI : MeasurableSpace Ω := F (continuousLocal_physicalDyadicTime k i)
  have hk (j : ℕ) : Measurable (fun ω =>
      (continuousLocal_originalQVApprox M (continuousLocal_physicalDyadicTime k i) (u k i j) ω : EReal)) :=
    (hs j).measurable.coe_real_ereal
  exact ((Measurable.liminf hk).ereal_toReal).stronglyMeasurable

 theorem continuousLocal_originalDyadicClockValues_exist {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    ∃ u : ℕ → ℕ → ℕ → ℕ, (∀ k i, StrictMono (u k i)) ∧
      ∀ᵐ ω ∂P, ∀ k i : ℕ, continuousLocal_originalDyadicClockValue M u k i ω=
        A (continuousLocal_physicalDyadicTime k i) ω := by
  have hx (k i : ℕ) := (continuousLocal_originalQVApprox_tendstoInMeasure hA
    (continuousLocal_physicalDyadicTime k i)).exists_seq_tendsto_ae
  choose u hu hl using hx
  have hall : ∀ᵐ ω ∂P, ∀ k i : ℕ, Tendsto
      (fun j => continuousLocal_originalQVApprox M (continuousLocal_physicalDyadicTime k i) (u k i j) ω)
      atTop (𝓝 (A (continuousLocal_physicalDyadicTime k i) ω)) :=
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun i => hl k i))
  exact ⟨u,hu,hall.mono (fun ω hω k i => continuousLocal_real_liminf_toReal (hω k i))⟩

end
end ProSto.Martingales
