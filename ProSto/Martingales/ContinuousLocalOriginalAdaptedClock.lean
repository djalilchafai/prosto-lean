import ProSto.Martingales.ContinuousLocalOriginalDyadicClockValues
import ProSto.Martingales.ContinuousLocalPhysicalDyadicCell

/-! Actual original-filtration clock construction from countably many
adapted dyadic values, using only left physical approximations. Simultaneous
AE identity with the continuous auxiliary clock is proved; it is never
used to infer raw original adaptation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_originalAdaptedClock {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (u : ℕ → ℕ → ℕ → ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (liminf (fun k => (continuousLocal_originalDyadicClockValue M u k
    (continuousLocal_physicalDyadicCell k t) ω : EReal)) atTop).toReal

lemma continuousLocal_originalAdaptedClock_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M)
    (u : ℕ → ℕ → ℕ → ℕ) : StronglyAdapted F (continuousLocal_originalAdaptedClock M u) := by
  intro t
  have hs (k : ℕ) : StronglyMeasurable[F t]
      (continuousLocal_originalDyadicClockValue M u k (continuousLocal_physicalDyadicCell k t)) :=
    (continuousLocal_originalDyadicClockValue_measurable F M hm u k _).mono
      (F.mono (continuousLocal_physicalDyadicCell_bounds k t).1)
  letI : MeasurableSpace Ω := F t
  have hk (k : ℕ) : Measurable (fun ω => (continuousLocal_originalDyadicClockValue M u k
      (continuousLocal_physicalDyadicCell k t) ω : EReal)) := (hs k).measurable.coe_real_ereal
  exact ((Measurable.liminf hk).ereal_toReal).stronglyMeasurable

 theorem continuousLocal_originalAdaptedClock_identification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ) (u : ℕ → ℕ → ℕ → ℕ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (he : ∀ᵐ ω ∂P, ∀ k i : ℕ, continuousLocal_originalDyadicClockValue M u k i ω=
      A (continuousLocal_physicalDyadicTime k i) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, continuousLocal_originalAdaptedClock M u t ω=A t ω := by
  filter_upwards [hc,he] with ω hcω heω
  intro t
  have hs : Tendsto (fun k => A (continuousLocal_physicalDyadicTime k
      (continuousLocal_physicalDyadicCell k t)) ω) atTop (𝓝 (A t ω)) :=
    hcω.continuousAt.tendsto.comp (continuousLocal_physicalDyadicCell_left_tendsto t)
  have heq : (fun k => continuousLocal_originalDyadicClockValue M u k
      (continuousLocal_physicalDyadicCell k t) ω)=
      (fun k => A (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω) :=
    funext (fun k => heω k _)
  rw [← heq] at hs
  exact continuousLocal_real_liminf_toReal hs

end
end ProSto.Martingales
