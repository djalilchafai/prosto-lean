import ProSto.Martingales.ContinuousLocalCausalClockIdentification

/-! Finite real bounded past envelopes, on every raw sample, without an
assumption that the input path is monotone or continuous. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_causalClockRealEnvelope {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : ℝ := (continuousLocal_causalClockEnvelope A K t ω).toReal

 theorem continuousLocal_causalClockEnvelope_ne_top {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : continuousLocal_causalClockEnvelope A K t ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (continuousLocal_causalClockEnvelope_le A K t ω)

 theorem continuousLocal_causalClockRealEnvelope_nonneg {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : 0 ≤ continuousLocal_causalClockRealEnvelope A K t ω := ENNReal.toReal_nonneg

 theorem continuousLocal_causalClockRealEnvelope_le {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (hK : 0 ≤ K) (ω : Ω) : continuousLocal_causalClockRealEnvelope A K t ω ≤ K := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (continuousLocal_causalClockEnvelope_le A K t ω)).trans_eq
    (ENNReal.toReal_ofReal hK)

 theorem continuousLocal_causalClockRealEnvelope_mono {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : Monotone (fun t => continuousLocal_causalClockRealEnvelope A K t ω) := by
  intro s t hst
  exact ENNReal.toReal_mono (continuousLocal_causalClockEnvelope_ne_top A K t ω)
    (continuousLocal_causalClockEnvelope_mono A K ω hst)

 theorem continuousLocal_causalClockRealEnvelope_zero {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : continuousLocal_causalClockRealEnvelope A K 0 ω=0 := by
  simp [continuousLocal_causalClockRealEnvelope,continuousLocal_causalClockEnvelope_zero]

 theorem continuousLocal_causalClockRealEnvelope_nonpositive {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ht : t ≤ 0) (ω : Ω) : continuousLocal_causalClockRealEnvelope A K t ω=0 := by
  apply le_antisymm _ (continuousLocal_causalClockRealEnvelope_nonneg A K t ω)
  exact (continuousLocal_causalClockRealEnvelope_mono A K ω ht).trans_eq
    (continuousLocal_causalClockRealEnvelope_zero A K ω)

 theorem continuousLocal_causalClockRealEnvelope_leftContinuous {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K t : ℝ) (ω : Ω) : ContinuousWithinAt
      (fun s => continuousLocal_causalClockRealEnvelope A K s ω) (Iic t) t := by
  change Tendsto (fun s => (continuousLocal_causalClockEnvelope A K s ω).toReal)
    (𝓝[Iic t] t) (𝓝 (continuousLocal_causalClockEnvelope A K t ω).toReal)
  exact (ENNReal.tendsto_toReal (continuousLocal_causalClockEnvelope_ne_top A K t ω)).comp
    (continuousLocal_causalClockEnvelope_leftContinuous A K t ω).tendsto

 theorem continuousLocal_causalClockRealEnvelope_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K s : ℝ) (t : ℝ≥0) (hst : s ≤ t) : Measurable[F t]
      (continuousLocal_causalClockRealEnvelope A K s) := by
  by_cases hs : 0 ≤ s
  · have he : (s.toNNReal : ℝ)=s := Real.coe_toNNReal s hs
    have hst' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
    have hm := (continuousLocal_causalClockEnvelope_measurable F A ha K s.toNNReal).mono
      (F.mono hst') le_rfl
    change Measurable[F t] (fun ω => (continuousLocal_causalClockEnvelope A K s ω).toReal)
    simpa only [he] using hm.ennreal_toReal
  · have he : continuousLocal_causalClockRealEnvelope A K s=(fun _ : Ω => 0) :=
      funext (continuousLocal_causalClockRealEnvelope_nonpositive A K s (le_of_not_ge hs))
    rw [he]
    exact measurable_const

end
end ProSto.Martingales
