import ProSto.Martingales.ContinuousLocalRawBoundedQuadraticPair
import ProSto.Martingales.ContinuousLocalBoundedLocalizationStage

/-! Derived actual bounded-localization clock families on the explicitly
constructed complete auxiliary model. No clock compatibility or globally
assembled bracket is assumed or asserted by this family stage. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

structure SourceLocalizedQuadraticClockFamily {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (L : SourceContinuousLocalizingSequence F P) where
  clock : ℕ → ℝ≥0 → Ω → ℝ
  intrinsic : ∀ n, IsSourceContinuousBracket F P (stoppedProcess X (L.time n)) (clock n)
  actualQV : ∀ n, IsSourceContinuousQuadraticVariation F P (stoppedProcess X (L.time n)) (clock n)
  continuous : ∀ n ω, Continuous (fun t => clock n t ω)
  zero : ∀ n ω, clock n 0 ω=0
  monotone : ∀ n ω, Monotone (fun t => clock n t ω)
  compensated : ∀ n, Martingale (fun t ω =>
    (stoppedProcess X (L.time n) t ω-stoppedProcess X (L.time n) 0 ω)^2-clock n t ω) F P

 def continuousLocal_localizedClockFamily {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (hF : BrownianCompleteFiltration P F) (X : ℝ≥0 → Ω → ℝ)
    (hxc : ∀ ω, Continuous (fun t => X t ω)) (L : SourceContinuousLocalizingSequence F P)
    (hm : ∀ n, Martingale (stoppedProcess X (L.time n)) F P)
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess X (L.time n) t ω| ≤ (n : ℝ)+1) :
    SourceLocalizedQuadraticClockFamily F P X L := by
  classical
  have hx (n : ℕ) := continuousLocal_complete_raw_bounded_quadratic_pair hF (hm n) ((n : ℝ)+1)
    (by positivity) (hb n) (continuousLocal_raw_stopped_continuous X hxc (L.time n))
  choose C hI hQ hcont hzero hmono hcomp using hx
  exact {
    clock := C
    intrinsic := hI
    actualQV := hQ
    continuous := hcont
    zero := hzero
    monotone := hmono
    compensated := hcomp }

 theorem continuousLocal_completed_localizedClockFamily {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ X : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      ∃ L : SourceContinuousLocalizingSequence (continuousLocalCompletedAugmentedFiltration P F) P.completion,
      ∃ C : SourceLocalizedQuadraticClockFamily (continuousLocalCompletedAugmentedFiltration P F) P.completion X L,
        IsSourceContinuousLocalMartingale (continuousLocalCompletedAugmentedFiltration P F) P.completion X ∧
        (∀ ω, Continuous (fun t => X t ω)) ∧ (∀ ω, X 0 ω=0) ∧
        ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω-M 0 ω=X t ω := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨X,hx,hxc,hx0,he,L,hm,hb⟩ := continuousLocal_completed_bounded_localization P F M hM
  let C := continuousLocal_localizedClockFamily (continuousLocalCompletedAugmentedFiltration_complete P F)
    X hxc L hm (fun n => Eventually.of_forall (fun ω t => hb n t ω))
  exact ⟨X,L,C,hx,hxc,hx0,he⟩

end
end ProSto.Martingales
