import ProSto.Brownian.ItoSourceHorizonZeroExtension

/-! Completed integrals at different horizons are compared through actual
zero-extended input classes in a single global time × probability L2
space. No cross-horizon compatibility is supplied as a primitive premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

namespace ItoSourceDyadicElement
lemma globalTimeLp_tendsto (a : ℕ → ItoSourceDyadicElement P F T)
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hE : itoSourceExpectedEnergy P H T < ∞)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2))
    (ha : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L)) :
    Tendsto (fun n => (a n).globalTimeLp) atTop (𝓝 (sourceItoHorizonLp H hH hc T hE)) := by
  rw [tendsto_iff_edist_tendsto_0] at ha ⊢
  simpa only [globalTimeLp_horizon_edist _ H hH hc hE L hL] using ha

lemma cross_horizon_integralLp_edist (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F S) (b : ItoSourceDyadicElement P F T) :
    edist (a.integralLp hB j) (b.integralLp hB j) = edist a.globalTimeLp b.globalTimeLp := by
  rw [integralLp,integralLp,globalTimeLp,globalTimeLp,Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
  exact a.cross_horizon_L2_isometry hB j b
end ItoSourceDyadicElement

theorem itoSourceDyadicIntegral_cross_horizon_limit_edist
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ℕ → ItoSourceDyadicElement P F S) (b : ℕ → ItoSourceDyadicElement P F T)
    (L M : Lp ℝ 2 ((volume : Measure ℝ).prod P)) (I J : Lp ℝ 2 P)
    (ha : Tendsto (fun n => (a n).globalTimeLp) atTop (𝓝 L))
    (hb : Tendsto (fun n => (b n).globalTimeLp) atTop (𝓝 M))
    (hI : Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I))
    (hJ : Tendsto (fun n => (b n).integralLp hB j) atTop (𝓝 J)) :
    edist I J = edist L M := by
  have hleft := hI.edist hJ
  have he : (fun n => edist ((a n).integralLp hB j) ((b n).integralLp hB j)) =
      (fun n => edist (a n).globalTimeLp (b n).globalTimeLp) :=
    funext (fun n => ItoSourceDyadicElement.cross_horizon_integralLp_edist hB j (a n) (b n))
  rw [he] at hleft
  exact tendsto_nhds_unique hleft (ha.edist hb)

/-- Exact completed cross-horizon isometry on the actual original inputs. -/
theorem sourceItoIntegralLp_cross_horizon_edist
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hE : itoSourceExpectedEnergy P H S < ∞)
    (K : ℝ≥0 → Ω → ℝ) (hK : Adapted F K)
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (hKE : itoSourceExpectedEnergy P K T < ∞) :
    edist (sourceItoIntegralLp hB j H hH hc S hE) (sourceItoIntegralLp hB j K hK hkc T hKE) =
      eLpNorm (fun p : ℝ × Ω => sourceItoHorizonIntegrand H S p-sourceItoHorizonIntegrand K T p) 2
        ((volume : Measure ℝ).prod P) := by
  have hHm (t : ℝ≥0) : Measurable (H t) := (hH t).mono (F.le t) le_rfl
  have hKm (t : ℝ≥0) : Measurable (K t) := (hK t).mono (F.le t) le_rfl
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc S hE
  obtain ⟨b,M,hM,hb,hJ⟩ := sourceItoIntegralLp_approximation hB j K hK hkc T hKE
  have hag := ItoSourceDyadicElement.globalTimeLp_tendsto a H hHm hc hE L hL ha
  have hbg := ItoSourceDyadicElement.globalTimeLp_tendsto b K hKm hkc hKE M hM hb
  rw [itoSourceDyadicIntegral_cross_horizon_limit_edist hB j a b _ _ _ _ hag hbg hI hJ,
    Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [sourceItoHorizonLp_ae H hHm hc S hE,sourceItoHorizonLp_ae K hKm hkc T hKE]
    with p hp hq
  simp only [Pi.sub_apply,hp,hq]

/-- Input equivalence across horizons determines the same integral class.
Only equality of actual time × probability input functions is assumed. -/
theorem sourceItoIntegralLp_cross_horizon_ae_congr
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hE : itoSourceExpectedEnergy P H S < ∞)
    (K : ℝ≥0 → Ω → ℝ) (hK : Adapted F K)
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (hKE : itoSourceExpectedEnergy P K T < ∞)
    (heq : sourceItoHorizonIntegrand H S =ᵐ[(volume : Measure ℝ).prod P] sourceItoHorizonIntegrand K T) :
    sourceItoIntegralLp hB j H hH hc S hE = sourceItoIntegralLp hB j K hK hkc T hKE := by
  apply edist_eq_zero.mp
  rw [sourceItoIntegralLp_cross_horizon_edist hB j H hH hc hE K hK hkc hKE]
  have hz : (fun p : ℝ × Ω => sourceItoHorizonIntegrand H S p-sourceItoHorizonIntegrand K T p)
      =ᵐ[(volume : Measure ℝ).prod P] fun _ => (0 : ℝ) := by
    filter_upwards [heq] with p hp
    exact sub_eq_zero.mpr hp
  rw [eLpNorm_congr_ae hz]
  exact eLpNorm_zero

end
end ProSto.Brownian
