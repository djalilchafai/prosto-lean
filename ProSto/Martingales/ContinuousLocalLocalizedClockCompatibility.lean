import ProSto.Martingales.ContinuousLocalLocalizedQuadraticClockFamily
import ProSto.Martingales.ContinuousLocalQuadraticPastCompatibility
import ProSto.Martingales.ContinuousLocalPhysicalDyadicCell

/-! Compatibility of genuinely constructed localized clocks follows from
actual source-QV uniqueness on stopped past events, then countable dyadic
left approximations and actual raw clock continuity. No compatibility or
patching target is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
  {L : SourceContinuousLocalizingSequence F P}

lemma SourceLocalizedQuadraticClockFamily.compatibility_at
    (C : SourceLocalizedQuadraticClockFamily F P X L) (n m : ℕ) (hnm : n ≤ m) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ L.time n ω → C.clock n T ω=C.clock m T ω := by
  apply continuousLocal_actualQV_equal_on_past_event (C.actualQV n) (C.actualQV m) T
    {ω | (T : WithTop ℝ≥0) ≤ L.time n ω}
  filter_upwards [L.monotone_ae] with ω hω
  intro hT s hs
  have hsn : (s : WithTop ℝ≥0) ≤ L.time n ω :=
    (WithTop.coe_le_coe.mpr hs).trans hT
  have hsm : (s : WithTop ℝ≥0) ≤ L.time m ω := hsn.trans (hω hnm)
  rw [stoppedProcess_eq_of_le hsn,stoppedProcess_eq_of_le hsm]

lemma SourceLocalizedQuadraticClockFamily.compatibility_before
    (C : SourceLocalizedQuadraticClockFamily F P X L) (n m : ℕ) (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ L.time n ω →
      C.clock n t ω=C.clock m t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ k i : ℕ,
      (continuousLocal_physicalDyadicTime k i : WithTop ℝ≥0) ≤ L.time n ω →
        C.clock n (continuousLocal_physicalDyadicTime k i) ω=
          C.clock m (continuousLocal_physicalDyadicTime k i) ω :=
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun i => C.compatibility_at n m hnm _))
  filter_upwards [hall] with ω hω
  intro t ht
  have he (k : ℕ) : C.clock n (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω=
      C.clock m (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω :=
    hω k (continuousLocal_physicalDyadicCell k t)
      ((WithTop.coe_le_coe.mpr (continuousLocal_physicalDyadicCell_bounds k t).1).trans ht)
  have hn := (C.continuous n ω).continuousAt.tendsto.comp (continuousLocal_physicalDyadicCell_left_tendsto t)
  have hm := (C.continuous m ω).continuousAt.tendsto.comp (continuousLocal_physicalDyadicCell_left_tendsto t)
  have heq : (fun k => C.clock n (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω)=
      (fun k => C.clock m (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω) := funext he
  change Tendsto (fun k => C.clock n (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω)
    atTop (𝓝 (C.clock n t ω)) at hn
  change Tendsto (fun k => C.clock m (continuousLocal_physicalDyadicTime k (continuousLocal_physicalDyadicCell k t)) ω)
    atTop (𝓝 (C.clock m t ω)) at hm
  rw [heq] at hn
  exact tendsto_nhds_unique hn hm

 theorem SourceLocalizedQuadraticClockFamily.compatibility
    (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ L.time n ω → C.clock n t ω=C.clock m t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · exact (C.compatibility_before n m hnm).mono (fun ω hω _ => hω)
  · exact Eventually.of_forall (fun ω h => (hnm h).elim)

end
end ProSto.Martingales
