import ProSto.Brownian.ItoSourcePartitionLeftSampling
import ProSto.Brownian.ItoSourceFiniteFamilyCompletion

/-! Original left partition sums as actual finite adapted interval
families, with exact comparison to the completed source integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
namespace SourceItoDeterministicPartition
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def intervalFamily (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hH2 : ∀ t, MemLp (H t) 2 P) : ItoSourceIntervalFamily P F (Fin π.intervals) where
  start := fun i => π.time i.val
  stop := fun i => π.time (i.val+1)
  ordered := fun i => π.monotone (Nat.le_succ i.val)
  coefficient := fun i => H (π.time i.val)
  measurable := fun i => hH (π.time i.val)
  memLp := fun i => hH2 (π.time i.val)

lemma intervalFamily_sum {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hH2 : ∀ t, MemLp (H t) 2 P) (j : Fin d) (ω : Ω) :
    (π.intervalFamily H hH hH2).sum (B := B) j ω=π.stochasticSum (fun t ω => B t ω j) H ω := by
  change (∑ i : Fin π.intervals, H (π.time i.val) ω*(B (π.time (i.val+1)) ω j-B (π.time i.val) ω j))=_
  exact Fin.sum_univ_eq_sum_range (fun i => H (π.time i) ω*(B (π.time (i+1)) ω j-B (π.time i) ω j)) π.intervals

lemma intervalFamily_integrand (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hH2 : ∀ t, MemLp (H t) 2 P) (p : ℝ × Ω) :
    (π.intervalFamily H hH hH2).integrand p=
      itoSourceElementaryIntegrand π.time (fun i => H (π.time i)) π.intervals p.1 p.2 := by
  change (∑ i : Fin π.intervals, if p.1 ∈ Ioc (π.time i.val : ℝ) (π.time (i.val+1) : ℝ)
    then H (π.time i.val) p.2 else 0)=_
  exact Fin.sum_univ_eq_sum_range (fun i => if p.1 ∈ Ioc (π.time i : ℝ) (π.time (i+1) : ℝ)
    then H (π.time i) p.2 else 0) π.intervals

lemma intervalFamily_integrand_ae (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hH2 : ∀ t, MemLp (H t) 2 P) :
    (π.intervalFamily H hH hH2).integrand =ᵐ[(volume : Measure ℝ).prod P]
      (fun p => π.stepIntegrand H p.1 p.2) := by
  have hh := (itoSourceElementaryCadlagIntegrand_ae P π.time (fun i => H (π.time i)) π.intervals).symm
  filter_upwards [hh] with p hp
  exact (π.intervalFamily_integrand H hH hH2 p).trans hp

lemma intervalFamily_integrand_support (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hH2 : ∀ t, MemLp (H t) 2 P) (p : ℝ × Ω)
    (hp : p ∉ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)) :
    (π.intervalFamily H hH hH2).integrand p=0 := by
  unfold ItoSourceIntervalFamily.integrand
  apply Finset.sum_eq_zero
  intro i hi
  change (if p.1 ∈ Ioc (π.time i.val : ℝ) (π.time (i.val+1) : ℝ) then H (π.time i.val) p.2 else 0)=0
  apply ite_eq_right
  intro hc
  have hleft : (0 : ℝ) < p.1 := lt_of_le_of_lt (π.time i.val).coe_nonneg hc.1
  have hright : p.1 ≤ (T : ℝ) := hc.2.trans (by exact_mod_cast π.time_le_horizon (Nat.succ_le_of_lt i.isLt))
  exact hp ⟨⟨hleft,hright⟩,mem_univ _⟩

lemma intervalFamily_completed_edist {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (π : SourceItoDeterministicPartition T) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hH2 : ∀ t, MemLp (H t) 2 P) (hE : itoSourceExpectedEnergy P H T < ∞) :
    edist ((π.intervalFamily H hH hH2).integralLp hB j) (sourceItoIntegralLp hB j H hH hc T hE)=
      eLpNorm (fun p : ℝ × Ω => π.stepIntegrand H p.1 p.2-H (Real.toNNReal p.1) p.2)
        2 (itoSourceTimeProbability P T) := by
  let a := π.intervalFamily H hH hH2
  rw [sourceItoIntervalFamily_completed_edist hB j a H hH hc T hE,
    ItoSourceIntervalFamily.globalTimeLp,sourceItoHorizonLp,Lp.edist_toLp_toLp]
  have hnorm : eLpNorm (fun p : ℝ × Ω => a.integrand p-sourceItoHorizonIntegrand H T p)
      2 ((volume : Measure ℝ).prod P)=
      eLpNorm (fun p : ℝ × Ω => a.integrand p-H (Real.toNNReal p.1) p.2) 2 (itoSourceTimeProbability P T) := by
    rw [itoSourceTimeProbability,Measure.restrict_prod_eq_prod_univ,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet]
    apply eLpNorm_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)
    · simp only [sourceItoHorizonIntegrand,indicator_of_mem hp]
    · simp only [sourceItoHorizonIntegrand,indicator_of_notMem hp,sub_zero]
      exact π.intervalFamily_integrand_support H hH hH2 p hp
  change eLpNorm (fun p : ℝ × Ω => a.integrand p-sourceItoHorizonIntegrand H T p)
    2 ((volume : Measure ℝ).prod P)=_
  rw [hnorm]
  apply eLpNorm_congr_ae
  have hle : itoSourceTimeProbability P T ≤ (volume : Measure ℝ).prod P := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hae := (Measure.absolutelyContinuous_of_le hle).ae_le (π.intervalFamily_integrand_ae H hH hH2)
  filter_upwards [hae] with p hp
  exact congrArg (fun x : ℝ => x-H (Real.toNNReal p.1) p.2) hp

end SourceItoDeterministicPartition
end
end ProSto.Brownian
