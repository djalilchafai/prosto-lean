import ProSto.Brownian.ItoSourceQuadraticZeroEnergyLocality
import ProSto.Brownian.ItoSourceEnergyCutoffUcpCauchy

/-! Actual cutoff integrals agree on every initial interval on which the
original energy has not reached either cutoff. This is derived stochastic
locality, not an imposed relation on arbitrary integrals. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

structure SourceItoCutoffFamily (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) where
  process : ℕ → ℝ≥0 → Ω → ℝ
  adapted : ∀ n, StronglyAdapted F (process n)
  martingale : ∀ n, Martingale (process n) F P
  continuous_ae : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => process n t ω)
  memLp : ∀ n t, MemLp (process n t) 2 P
  zero : ∀ n ω, process n 0 ω=0
  integral : ∀ n t, process n t =ᵐ[P]
    (sourceItoIntegralLp hB j (sourceItoEnergyCutoffSequence H n)
      (sourceItoEnergyCutoffSequence_adapted F H hH n)
      (sourceItoEnergyCutoffSequence_cadlag P H hc n) t
      (sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n t) : Ω → ℝ)

lemma sourceItoCutoffFamily_exists
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    Nonempty (SourceItoCutoffFamily hB j H hH hc) := by
  obtain ⟨M,hM,_⟩ := sourceIto_energy_cutoff_ucp_cauchy_family_exists hB j H hH hc
  exact ⟨⟨M,fun n => (hM n).1,fun n => (hM n).2.1,
    fun n => (hM n).2.2.1,fun n => (hM n).2.2.2.1,
    fun n => (hM n).2.2.2.2.1,fun n => (hM n).2.2.2.2.2⟩⟩

lemma SourceItoCutoffFamily.locality
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) (m n : ℕ) (R : ℝ≥0) :
    ∀ᵐ ω ∂P, sourceItoLocalEnergy H R ω <
        min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ R → J.process m t ω=J.process n t ω := by
  let K := sourceItoEnergyCutoffSequence H
  let hKA (n : ℕ) := sourceItoEnergyCutoffSequence_adapted F H hH n
  let hKC (n : ℕ) := sourceItoEnergyCutoffSequence_cadlag P H hc n
  let hKE (n : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n
  let D := sourceItoDifference (K m) (K n)
  let hDA := sourceItoDifference_adapted (K m) (K n) (hKA m) (hKA n)
  let hDC := sourceItoDifference_cadlag (K m) (K n) (hKC m) (hKC n)
  have hQ := sourceIto_completed_process_difference_quadratic hB j (K m) (K n) (hKA m) (hKA n)
    (hKC m) (hKC n) (hKE m) (hKE n) (J.process m) (J.process n)
    (J.adapted m) (J.adapted n) (J.integral m) (J.integral n)
  have hDiffC : ∀ᵐ ω ∂P, Continuous (fun t => J.process m t ω-J.process n t ω) := by
    filter_upwards [J.continuous_ae m,J.continuous_ae n] with ω hm hn
    exact hm.sub hn
  have hA : StronglyAdapted F (sourceItoRealEnergy D) :=
    fun t => (sourceItoRealEnergy_adapted F D hDA t).stronglyMeasurable
  have hz (ω : Ω) : J.process m 0 ω-J.process n 0 ω=0 := by rw [J.zero,J.zero,sub_self]
  have hloc := itoSource_quadratic_zero_energy_locality P F
    (fun t ω => J.process m t ω-J.process n t ω) (sourceItoRealEnergy D)
    hQ.1 hA hQ.2 hDiffC (sourceItoRealEnergy_continuous_ae P D hDC)
    (sourceItoRealEnergy_monotone_ae P D hDC) hz (sourceItoRealEnergy_zero D)
    {ω | sourceItoLocalEnergy H R ω < min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞)} R
    (fun ω hω => sourceItoEnergyCutoff_difference_energy_zero_of_lt H ω _ _ R hω)
  filter_upwards [hloc] with ω hω he t ht
  exact sub_eq_zero.mp (hω he t ht)

end
end ProSto.Brownian
