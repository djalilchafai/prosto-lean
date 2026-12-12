import ProSto.Brownian.ItoSourceStoppedIntervalFamilies

/-! Actual expected energy and zero extensions are consistent under
restriction to smaller deterministic horizons, including zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma sourceItoHorizonIntegrand_nested (H : ℝ≥0 → Ω → ℝ) {S T : ℝ≥0} (hST : S ≤ T) :
    sourceItoHorizonIntegrand H S =
      (Ioc (0 : ℝ) (S : ℝ) ×ˢ univ).indicator (sourceItoHorizonIntegrand H T) := by
  funext p
  by_cases hs : p ∈ Ioc (0 : ℝ) (S : ℝ) ×ˢ (univ : Set Ω)
  · have ht : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω) :=
      ⟨⟨hs.1.1,hs.1.2.trans hST⟩,mem_univ _⟩
    simp only [sourceItoHorizonIntegrand,Set.indicator_of_mem hs,Set.indicator_of_mem ht]
  · simp only [sourceItoHorizonIntegrand,Set.indicator_of_notMem hs]

lemma itoSourceExpectedEnergy_finite_mono (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    {S T : ℝ≥0} (hST : S ≤ T) (hE : itoSourceExpectedEnergy P H T < ∞) :
    itoSourceExpectedEnergy P H S < ∞ := by
  apply (itoSourceExpectedEnergy_iff_memLp P H hH hc S).mpr
  apply (sourceItoHorizonIntegrand_memLp_iff H S).mp
  rw [sourceItoHorizonIntegrand_nested H hST]
  exact (sourceItoHorizonIntegrand_memLp H hH hc T hE).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet

namespace ItoSourceIntervalFamily
variable {F : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι]

def globalTimeLp (a : ItoSourceIntervalFamily P F ι) : Lp ℝ 2 ((volume : Measure ℝ).prod P) :=
  a.integrand_memLp.toLp a.integrand

def integralLp {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) : Lp ℝ 2 P :=
  (a.sum_memLp hB j).toLp (a.sum (B := B) j)

lemma integralLp_edist {κ : Type*} [Fintype κ] {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceIntervalFamily P F ι) (b : ItoSourceIntervalFamily P F κ) :
    edist (a.integralLp hB j) (b.integralLp hB j) = edist a.globalTimeLp b.globalTimeLp := by
  rw [integralLp,integralLp,globalTimeLp,globalTimeLp,Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
  exact a.difference_L2_isometry hB j b
end ItoSourceIntervalFamily

namespace ItoSourceDyadicElement
variable {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma intervalFamily_globalTimeLp (a : ItoSourceDyadicElement P F T) :
    a.intervalFamily.globalTimeLp = a.globalTimeLp := by
  apply Lp.ext
  have ha := a.intervalFamily.integrand_memLp.coeFn_toLp
  have hb := a.global_integrand_memLp.coeFn_toLp
  exact ha.trans (a.intervalFamily_integrand_ae.trans hb.symm)

lemma intervalFamily_integralLp (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (a : ItoSourceDyadicElement P F T) :
    a.intervalFamily.integralLp hB j = a.integralLp hB j := by
  apply Lp.ext
  have ha := (a.intervalFamily.sum_memLp hB j).coeFn_toLp
  have hb := (a.sum_memLp hB j).coeFn_toLp
  have he : a.intervalFamily.sum (B := B) j = a.sum (B := B) j :=
    funext (fun ω => a.intervalFamily_sum j ω)
  filter_upwards [ha,hb] with ω hpa hpb
  exact hpa.trans ((congrFun he ω).trans hpb.symm)

lemma stopped_intervalFamily_sum (a : ItoSourceDyadicElement P F T) (s : ℝ≥0) (j : Fin d) :
    (a.intervalFamily.stopped s).sum (B := B) j = a.process (B := B) j s := by
  funext ω
  rw [a.intervalFamily.stopped_sum s j ω]
  change (∑ i : Fin (2^a.level), a.coefficient i.val ω *
    (B (min s (itoSourceDyadicGrid T a.level (i.val+1))) ω j-
      B (min s (itoSourceDyadicGrid T a.level i.val)) ω j)) = _
  exact Fin.sum_univ_eq_sum_range (fun i => a.coefficient i ω *
    (B (min s (itoSourceDyadicGrid T a.level (i+1))) ω j-
      B (min s (itoSourceDyadicGrid T a.level i)) ω j)) (2^a.level)

lemma stopped_intervalFamily_integralLp (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) (a : ItoSourceDyadicElement P F T) (s : ℝ≥0) :
    (a.intervalFamily.stopped s).integralLp hB j = a.processLp hB j s := by
  apply Lp.ext
  have ha := (a.intervalFamily.stopped s).sum_memLp hB j |>.coeFn_toLp
  have hb := a.processLp_ae hB j s
  change ((a.intervalFamily.stopped s).integralLp hB j : Ω → ℝ) =ᵐ[P] _ at ha
  rw [a.stopped_intervalFamily_sum s j] at ha
  exact ha.trans hb.symm

lemma stopped_globalTimeLp_edist_le (a : ItoSourceDyadicElement P F T)
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {S : ℝ≥0} (hST : S ≤ T)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    edist (a.intervalFamily.stopped S).globalTimeLp
      (sourceItoHorizonLp H hH hc S (itoSourceExpectedEnergy_finite_mono H hH hc hST hE)) ≤
    edist a.globalTimeLp (sourceItoHorizonLp H hH hc T hE) := by
  rw [ItoSourceIntervalFamily.globalTimeLp,sourceItoHorizonLp,Lp.edist_toLp_toLp,
    globalTimeLp,sourceItoHorizonLp,Lp.edist_toLp_toLp]
  calc
    _ = eLpNorm ((Ioc (0 : ℝ) (S : ℝ) ×ˢ univ).indicator
        (fun p => a.integrand p-sourceItoHorizonIntegrand H T p)) 2 ((volume : Measure ℝ).prod P) := by
      apply eLpNorm_congr_ae
      filter_upwards [a.intervalFamily_integrand_ae] with p hp
      change (a.intervalFamily.stopped S).integrand p-sourceItoHorizonIntegrand H S p = _
      rw [a.intervalFamily.stopped_integrand,sourceItoHorizonIntegrand_nested H hST]
      by_cases hs : p ∈ Ioc (0 : ℝ) (S : ℝ) ×ˢ (univ : Set Ω)
      · simp only [Set.indicator_of_mem hs,hp]
      · simp only [Set.indicator_of_notMem hs,sub_self]
    _ ≤ _ := eLpNorm_indicator_le _ (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet

lemma stopped_globalTimeLp_tendsto (a : ℕ → ItoSourceDyadicElement P F T)
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {S : ℝ≥0} (hST : S ≤ T)
    (hE : itoSourceExpectedEnergy P H T < ∞)
    (ha : Tendsto (fun n => (a n).globalTimeLp) atTop (𝓝 (sourceItoHorizonLp H hH hc T hE))) :
    Tendsto (fun n => ((a n).intervalFamily.stopped S).globalTimeLp) atTop
      (𝓝 (sourceItoHorizonLp H hH hc S (itoSourceExpectedEnergy_finite_mono H hH hc hST hE))) := by
  rw [tendsto_iff_edist_tendsto_0] at ha ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ => bot_le) (fun n => (a n).stopped_globalTimeLp_edist_le H hH hc hST hE)

end ItoSourceDyadicElement
end
end ProSto.Brownian
