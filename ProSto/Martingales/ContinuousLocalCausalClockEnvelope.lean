import ProSto.Martingales.ContinuousLocalSourceDefinitions
import Mathlib.Topology.Order.LeftRightLim

/-! A countable, causally adapted bounded past envelope. This is a pure
clock-regularization prerequisite, not an intrinsic bracket-existence theorem.
No raw continuity of an arbitrary input is presumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_causalClockEnvelope {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) < t then
    ENNReal.ofReal (min K (max 0 (A (q : ℝ).toNNReal ω))) else 0

 theorem continuousLocal_causalClockEnvelope_le {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : continuousLocal_causalClockEnvelope A K t ω ≤ ENNReal.ofReal K := by
  apply iSup_le
  intro q
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · exact bot_le

 theorem continuousLocal_causalClockEnvelope_mono {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : Monotone (fun t => continuousLocal_causalClockEnvelope A K t ω) := by
  intro s t hst
  apply iSup_le
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ)<s
  · rw [ite_eq_left hq]
    exact le_iSup_of_le q (by rw [ite_eq_left ⟨hq.1,hq.2.trans_le hst⟩])
  · rw [ite_eq_right hq]
    exact bot_le

 theorem continuousLocal_causalClockEnvelope_zero {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : continuousLocal_causalClockEnvelope A K 0 ω=0 := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro q
  rw [ite_eq_right (by rintro ⟨h0,hq⟩; exact not_lt_of_ge h0 hq)]
  exact le_rfl

 theorem continuousLocal_causalClockEnvelope_leftLim {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : leftLim (fun s => continuousLocal_causalClockEnvelope A K s ω) t =
      continuousLocal_causalClockEnvelope A K t ω := by
  have hm := continuousLocal_causalClockEnvelope_mono A K ω
  rw [hm.leftLim_eq_sSup]
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨s,hs,rfl⟩
    exact hm hs.le
  · apply iSup_le
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ)<t
    · rw [ite_eq_left hq]
      have hmid : (q : ℝ)<((q : ℝ)+t)/2 ∧ ((q : ℝ)+t)/2<t := by constructor <;> linarith [hq.2]
      have hb : continuousLocal_causalClockEnvelope A K (((q : ℝ)+t)/2) ω ≤
          sSup ((fun s => continuousLocal_causalClockEnvelope A K s ω) '' Iio t) :=
        le_sSup (show continuousLocal_causalClockEnvelope A K (((q : ℝ)+t)/2) ω ∈
          ((fun s => continuousLocal_causalClockEnvelope A K s ω) '' Iio t) from
          ⟨((q : ℝ)+t)/2,hmid.2,rfl⟩)
      apply le_trans (b := continuousLocal_causalClockEnvelope A K (((q : ℝ)+t)/2) ω) _ hb
      exact le_iSup_of_le q (by rw [ite_eq_left ⟨hq.1,hmid.1⟩])
    · rw [ite_eq_right hq]
      exact bot_le

 theorem continuousLocal_causalClockEnvelope_leftContinuous {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : ContinuousWithinAt
      (fun s => continuousLocal_causalClockEnvelope A K s ω) (Iic t) t := by
  rw [← continuousWithinAt_Iio_iff_Iic]
  exact (continuousLocal_causalClockEnvelope_mono A K ω).continuousWithinAt_Iio_iff_leftLim_eq.mpr
    (continuousLocal_causalClockEnvelope_leftLim A K t ω)

 theorem continuousLocal_causalClockEnvelope_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (t : ℝ≥0) : Measurable[F t]
      (continuousLocal_causalClockEnvelope A K t) := by
  apply Measurable.iSup
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ)<t
  · simp only [ite_eq_left hq]
    have hqt : (q : ℝ).toNNReal ≤ t := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      exact hq.2.le
    exact ((measurable_const.min (measurable_const.max ((ha _).mono (F.mono hqt)).measurable)).ennreal_ofReal)
  · simpa only [ite_eq_right hq] using (measurable_const : Measurable[F t] (fun _ : Ω => (0 : ℝ≥0∞)))

end
end ProSto.Martingales
