import ProSto.Brownian.ItoSourceLocalCompactConvergence
import ProSto.Brownian.ItoSourceContinuousOverlap

/-! The local construction recovers the already completed global finite
expected-energy integral, as actual processes on the same probability
space. No agreement or convergence contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma SourceItoCutoffFamily.localProcess_integral
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc)
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (T : ℝ≥0) :
    J.localProcess T =ᵐ[P] (sourceItoIntegralLp hB j H hH hc T (hE T) : Ω → ℝ) := by
  obtain ⟨K,hKA,hKM,hKC,hK2,hK0,hKmean,hKI,hKvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hB j H hH hc hE
  have hloc (n : ℕ) : ∀ᵐ ω ∂P,
      sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ T → J.process n t ω=K t ω := by
    let L := sourceItoEnergyCutoffSequence H n
    let hLA := sourceItoEnergyCutoffSequence_adapted F H hH n
    let hLC := sourceItoEnergyCutoffSequence_cadlag P H hc n
    let hLE := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n
    let D := sourceItoDifference L H
    let hDA := sourceItoDifference_adapted L H hLA hH
    let hDC := sourceItoDifference_cadlag L H hLC hc
    have hQ := sourceIto_completed_process_difference_quadratic hB j L H hLA hH hLC hc
      hLE hE (J.process n) K (J.adapted n) hKA (J.integral n) hKI
    have hDiffC : ∀ᵐ ω ∂P, Continuous (fun t => J.process n t ω-K t ω) := by
      filter_upwards [J.continuous_ae n,hKC] with ω hj hk
      exact hj.sub hk
    have hA : StronglyAdapted F (sourceItoRealEnergy D) :=
      fun t => (sourceItoRealEnergy_adapted F D hDA t).stronglyMeasurable
    have hzero (ω : Ω) : J.process n 0 ω-K 0 ω=0 := by rw [J.zero,hK0,sub_self]
    have hh := itoSource_quadratic_zero_energy_locality P F
      (fun t ω => J.process n t ω-K t ω) (sourceItoRealEnergy D)
      hQ.1 hA hQ.2 hDiffC (sourceItoRealEnergy_continuous_ae P D hDC)
      (sourceItoRealEnergy_monotone_ae P D hDC) hzero (sourceItoRealEnergy_zero D)
      {ω | sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞)} T (by
        intro ω hω
        apply sourceItoRealEnergy_zero_of_zero_before
        intro t ht
        have he := (sourceItoLocalEnergy_monotone H ω ht).trans_lt hω
        change (if sourceItoLocalEnergy H t ω < ((n+1 : ℕ) : ℝ≥0∞) then H t ω else 0)-H t ω=0
        rw [ite_eq_left he,sub_self])
    filter_upwards [hh] with ω hω he t ht
    exact sub_eq_zero.mp (hω he t ht)
  have hall := ae_all_iff.mpr hloc
  have heq : J.localProcess T =ᵐ[P] K T := by
    filter_upwards [hall,J.localProcess_agrees T,sourceItoLocalEnergy_source_ae P H hc]
      with ω hω hG hfin
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfin T).2.ne
    have hn' : sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞) :=
      hn.trans_le (by exact_mod_cast Nat.le_succ n)
    exact (hG n hn' T le_rfl).trans (hω n hn' T le_rfl)
  exact heq.trans (hKI T)

lemma SourceItoCutoffFamily.localProcess_indistinguishable
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J K : SourceItoCutoffFamily hB j H hH hc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, J.localProcess t ω=K.localProcess t ω := by
  have he (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, J.process n t ω=K.process n t ω :=
    itoSource_continuous_indistinguishable P (J.process n) (K.process n)
      (J.continuous_ae n) (K.continuous_ae n)
      (fun t => (J.integral n t).trans (K.integral n t).symm)
  have hall := ae_all_iff.mpr he
  filter_upwards [hall] with ω hω t
  unfold localProcess
  congr 1
  exact funext (fun n => hω n t)

end
end ProSto.Brownian
