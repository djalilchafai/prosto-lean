import ProSto.Brownian.ItoSourceCrossHorizonDyadicIsometry

/-! Actual zero extension embeds finite-horizon integrands into one common
real-time × original-probability L2 space. The endpoint conventions are
reconciled by a deterministic null time, not by changing the raw process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def sourceItoHorizonIntegrand (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ × Ω → ℝ :=
  (Ioc (0 : ℝ) (T : ℝ) ×ˢ univ).indicator (fun p => H (Real.toNNReal p.1) p.2)

lemma sourceItoHorizonIntegrand_memLp_iff (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    MemLp (sourceItoHorizonIntegrand H T) 2 ((volume : Measure ℝ).prod P) ↔
      MemLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) 2 (itoSourceTimeProbability P T) := by
  rw [sourceItoHorizonIntegrand,memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet,itoSourceTimeProbability,
    Measure.restrict_prod_eq_prod_univ]

lemma sourceItoHorizonIntegrand_memLp (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) :
    MemLp (sourceItoHorizonIntegrand H T) 2 ((volume : Measure ℝ).prod P) :=
  (sourceItoHorizonIntegrand_memLp_iff H T).mpr
    ((itoSourceExpectedEnergy_iff_memLp P H hH hc T).mp hE)

def sourceItoHorizonLp (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) :
    Lp ℝ 2 ((volume : Measure ℝ).prod P) :=
  (sourceItoHorizonIntegrand_memLp H hH hc T hE).toLp (sourceItoHorizonIntegrand H T)

lemma sourceItoHorizonLp_ae (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) :
    (sourceItoHorizonLp H hH hc T hE : ℝ × Ω → ℝ) =ᵐ[(volume : Measure ℝ).prod P]
      sourceItoHorizonIntegrand H T := MemLp.coeFn_toLp _

namespace ItoSourceDyadicElement
variable {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

lemma global_integrand_memLp (a : ItoSourceDyadicElement P F T) :
    MemLp a.integrand 2 ((volume : Measure ℝ).prod P) :=
  itoSourceElementaryCadlagIntegrand_product_memLp P (itoSourceDyadicGrid T a.level)
    (itoSourceDyadicGrid_monotone T a.level) a.coefficient
    (fun i => (a.measurable i).mono (F.le _) le_rfl) a.memLp (2^a.level)

def globalTimeLp (a : ItoSourceDyadicElement P F T) :
    Lp ℝ 2 ((volume : Measure ℝ).prod P) :=
  a.global_integrand_memLp.toLp a.integrand

lemma integrand_horizon_indicator_ae (a : ItoSourceDyadicElement P F T) :
    a.integrand =ᵐ[(volume : Measure ℝ).prod P]
      (Ioc (0 : ℝ) (T : ℝ) ×ˢ univ).indicator a.integrand := by
  have hne := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := P)).ae ((volume : Measure ℝ).ae_ne 0)
  filter_upwards [hne] with p hp
  by_cases hs : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs]
    have hout : p.1 ∉ Ico (0 : ℝ) (T : ℝ) := by
      intro hmem
      apply hs
      exact ⟨⟨lt_of_le_of_ne hmem.1 hp.symm,hmem.2.le⟩,mem_univ p.2⟩
    exact itoSourceDyadicIntegrand_zero_outside T a.coefficient a.level p.1 hout p.2

lemma global_horizon_difference_norm (a : ItoSourceDyadicElement P F T)
    (H : ℝ≥0 → Ω → ℝ) :
    eLpNorm (fun p : ℝ × Ω => a.integrand p-sourceItoHorizonIntegrand H T p) 2
      ((volume : Measure ℝ).prod P) =
    eLpNorm (fun p : ℝ × Ω => a.integrand p-H (Real.toNNReal p.1) p.2) 2
      (itoSourceTimeProbability P T) := by
  rw [itoSourceTimeProbability,Measure.restrict_prod_eq_prod_univ,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [a.integrand_horizon_indicator_ae] with p hp
  change a.integrand p-(Ioc (0 : ℝ) (T : ℝ) ×ˢ univ).indicator
      (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) p = _
  by_cases hs : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)
  · simp only [Set.indicator_of_mem hs]
  · simp only [Set.indicator_of_notMem hs] at hp ⊢
    rw [hp,sub_zero]

lemma globalTimeLp_horizon_edist (a : ItoSourceDyadicElement P F T)
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hE : itoSourceExpectedEnergy P H T < ∞)
    (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (hL : (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (Real.toNNReal p.1) p.2)) :
    edist a.globalTimeLp (sourceItoHorizonLp H hH hc T hE) = edist a.timeLp L := by
  rw [globalTimeLp,sourceItoHorizonLp,Lp.edist_toLp_toLp]
  change eLpNorm (fun p : ℝ × Ω => a.integrand p-sourceItoHorizonIntegrand H T p) 2 _ = _
  rw [a.global_horizon_difference_norm,Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [MemLp.coeFn_toLp a.integrand_memLp,hL] with p hp hq
  simp only [Pi.sub_apply,timeLp] at *
  rw [hp,hq]

end ItoSourceDyadicElement
end
end ProSto.Brownian
