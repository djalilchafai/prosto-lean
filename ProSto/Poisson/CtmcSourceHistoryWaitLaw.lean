import ProSto.Poisson.CtmcSourceWaitingArray

/-! Derive the literal conditional finite-history clock law from the
original independent array and embedded path. Raw restricted measures
include null histories; no conditional law is supplied as a premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

def sourceCtmcWaitVector {m : ℕ} (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ)
    (ω : Ω) (i : Fin m) : ℝ := sourceCtmcWait Z A i.val ω

theorem sourceCtmc_history_wait_restricted_law (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    {m : ℕ} (z : Fin m → S) :
    (P.restrict {ω | sourceCtmcHistory (m := m) Z ω=z}).map (sourceCtmcWaitVector (m := m) Z A) =
      P {ω | sourceCtmcHistory (m := m) Z ω=z} •
        Measure.pi (fun i : Fin m => expMeasure (rate (z i))) := by
  have hH : Measurable (sourceCtmcHistory (m := m) Z) :=
    measurable_pi_iff.mpr (fun i => hZ i.val)
  have hV : Measurable (sourceCtmcWaitVector (m := m) Z A) :=
    measurable_pi_iff.mpr (fun i => sourceCtmcWait_measurable Z hZ A hA i.val)
  have hF : Measurable (sourceCtmcFixedWaitVector A z) :=
    measurable_pi_iff.mpr (fun i => hA (z i,i.val))
  have hl := sourceCtmc_fixed_history_wait_law P A rate hlaw hiA z
  have hind := sourceCtmc_history_fixed_wait_independent P Z hZ A hZA z
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hV hB, Measure.restrict_apply (hV hB), Measure.smul_apply,
    smul_eq_mul, ← hl.map_eq, Measure.map_apply hF hB]
  have he : (sourceCtmcWaitVector (m := m) Z A) ⁻¹' B ∩ {ω | sourceCtmcHistory Z ω=z} =
      {ω | sourceCtmcHistory Z ω=z} ∩ (sourceCtmcFixedWaitVector A z) ⁻¹' B := by
    ext ω
    have hsame (hω : sourceCtmcHistory (m := m) Z ω=z) :
        sourceCtmcWaitVector Z A ω = sourceCtmcFixedWaitVector A z ω := by
      funext i
      change A (Z i.val ω,i.val) ω = A (z i,i.val) ω
      rw [show Z i.val ω=z i from congrFun hω i]
    constructor
    · rintro ⟨hω,hz⟩
      exact ⟨hz, by simpa only [Set.mem_preimage, hsame hz] using hω⟩
    · rintro ⟨hz,hω⟩
      exact ⟨by simpa only [Set.mem_preimage, hsame hz] using hω,hz⟩
  rw [he]
  exact hind.measure_inter_preimage_eq_mul {z} B (measurableSet_singleton z) hB

end ProSto.Poisson
