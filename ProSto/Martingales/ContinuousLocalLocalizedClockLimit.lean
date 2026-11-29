import ProSto.Martingales.ContinuousLocalLocalizedClockCompatibility
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess

/-! An actual adapted clock patched from the derived compatible localized
clocks. Finite compact stabilization, AE continuity and monotonicity are
proved from compatibility and escaping localizers; no clock limit or
patching contract is an input. Raw path regularization is subsequent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
  {L : SourceContinuousLocalizingSequence F P}

def continuousLocal_localizedClockLimit (C : SourceLocalizedQuadraticClockFamily F P X L)
    (t : ℝ≥0) (ω : Ω) : ℝ := (liminf (fun n => (C.clock n t ω : EReal)) atTop).toReal

lemma continuousLocal_localizedClockLimit_adapted (C : SourceLocalizedQuadraticClockFamily F P X L) :
    StronglyAdapted F (continuousLocal_localizedClockLimit C) := by
  intro t
  let D : ℕ → Ω → ℝ := fun n => C.clock n t
  have hs (n : ℕ) : StronglyMeasurable[F t] (D n) := (C.intrinsic n).adapted t
  change StronglyMeasurable[F t] (fun ω => (liminf (fun n => (D n ω : EReal)) atTop).toReal)
  letI : MeasurableSpace Ω := F t
  have hk (n : ℕ) : Measurable (fun ω => (D n ω : EReal)) :=
    (hs n).measurable.coe_real_ereal
  exact ((Measurable.liminf hk).ereal_toReal).stronglyMeasurable

lemma continuousLocal_localizedClockLimit_zero (C : SourceLocalizedQuadraticClockFamily F P X L) (ω : Ω) :
    continuousLocal_localizedClockLimit C 0 ω=0 := by
  unfold continuousLocal_localizedClockLimit
  simp only [C.zero,EReal.coe_zero]
  simp

 theorem continuousLocal_localizedClockLimit_compact_data (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ N : ℕ,
      (∀ t ≤ T, continuousLocal_localizedClockLimit C t ω=C.clock N t ω) ∧
      ∀ n ≥ N, ∀ t ≤ T, C.clock n t ω=C.clock N t ω := by
  filter_upwards [C.compatibility,L.diverges_ae] with ω hcompat hdiv
  intro T
  obtain ⟨N,hN⟩ := (hdiv T).exists
  have hstable (n : ℕ) (hn : N ≤ n) (t : ℝ≥0) (ht : t ≤ T) :
      C.clock n t ω=C.clock N t ω :=
    (hcompat N n hn t ((WithTop.coe_le_coe.mpr ht).trans hN)).symm
  refine ⟨N,?_,hstable⟩
  intro t ht
  apply continuousLocal_real_liminf_toReal
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hstable n hn t ht

 theorem continuousLocal_localizedClockLimit_before_stop (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ L.time n ω →
      continuousLocal_localizedClockLimit C t ω=C.clock n t ω := by
  filter_upwards [C.compatibility,continuousLocal_localizedClockLimit_compact_data C] with ω hcompat hcompact
  intro n t ht
  obtain ⟨N,he,hs⟩ := hcompact t
  calc
    continuousLocal_localizedClockLimit C t ω=C.clock N t ω := he t le_rfl
    _ = C.clock (max n N) t ω := (hs (max n N) (le_max_right _ _) t le_rfl).symm
    _ = C.clock n t ω := (hcompat n (max n N) (le_max_left _ _) t ht).symm

 theorem continuousLocal_localizedClockLimit_continuous (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∀ᵐ ω ∂P, Continuous (fun t => continuousLocal_localizedClockLimit C t ω) := by
  filter_upwards [continuousLocal_localizedClockLimit_compact_data C] with ω hcompact
  apply continuous_iff_continuousAt.2
  intro s
  obtain ⟨T,hT⟩ := exists_nat_gt (s : ℝ)
  have hsT : s < (T : ℝ≥0) := by exact_mod_cast hT
  obtain ⟨N,he,hs⟩ := hcompact (T : ℝ≥0)
  have hlocal : (fun t => continuousLocal_localizedClockLimit C t ω) =ᶠ[𝓝 s]
      (fun t => C.clock N t ω) := by
    filter_upwards [eventually_lt_nhds hsT] with t ht
    exact he t ht.le
  exact (C.continuous N ω).continuousAt.congr_of_eventuallyEq hlocal

 theorem continuousLocal_localizedClockLimit_monotone (C : SourceLocalizedQuadraticClockFamily F P X L) :
    ∀ᵐ ω ∂P, Monotone (fun t => continuousLocal_localizedClockLimit C t ω) := by
  filter_upwards [continuousLocal_localizedClockLimit_compact_data C] with ω hcompact
  intro s t hst
  obtain ⟨N,he,hs⟩ := hcompact t
  change continuousLocal_localizedClockLimit C s ω ≤ continuousLocal_localizedClockLimit C t ω
  rw [he s hst,he t le_rfl]
  exact C.monotone N ω hst

end
end ProSto.Martingales
