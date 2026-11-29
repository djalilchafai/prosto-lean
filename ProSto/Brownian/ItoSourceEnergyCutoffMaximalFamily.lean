import ProSto.Brownian.ItoSourceQuadraticMaximalAE
import ProSto.Brownian.ItoSourceEnergyCutoffDifferenceBound

/-! Primitive adapted AE-càdlàg inputs produce actual energy-cutoff Itô
martingales with a derived compact-time difference probability bound.
No input moments, desired locality, maximal inequality or convergence
contract is assumed. Untruncated local-integral construction is subsequent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def sourceItoEnergyCutoffSequence (H : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  sourceItoEnergyCutoff H ((n+1 : ℕ) : ℝ≥0∞)

lemma sourceItoEnergyCutoffSequence_adapted (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (n : ℕ) :
    Adapted F (sourceItoEnergyCutoffSequence H n) := sourceItoEnergyCutoff_adapted F H hH _

lemma sourceItoEnergyCutoffSequence_cadlag (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (n : ℕ) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoEnergyCutoffSequence H n t ω) :=
  sourceItoEnergyCutoff_cadlag_ae P H hc _

lemma sourceItoEnergyCutoffSequence_finiteEnergy (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (n : ℕ) :
    ItoSourceLocallyFiniteExpectedEnergy P (sourceItoEnergyCutoffSequence H n) :=
  sourceItoEnergyCutoff_locallyFiniteExpectedEnergy P F H hH hc (by simp)

theorem sourceIto_energy_cutoff_maximal_family_exists
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ M : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, StronglyAdapted F (M n) ∧ Martingale (M n) F P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => M n t ω)) ∧ (∀ t, MemLp (M n t) 2 P) ∧
        (∀ ω, M n 0 ω=0) ∧
        (∀ t, M n t =ᵐ[P] (sourceItoIntegralLp hB j (sourceItoEnergyCutoffSequence H n)
          (sourceItoEnergyCutoffSequence_adapted F H hH n) (sourceItoEnergyCutoffSequence_cadlag P H hc n) t
          (sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n t) : Ω → ℝ))) ∧
      ∀ (m n : ℕ) (ε b : ℝ), 0 < ε → 0 < b → ∀ R : ℝ≥0,
        P {ω | ε ≤ pathSupremum (B := fun t ω => |M m t ω-M n t ω|) R ω} ≤
          ENNReal.ofReal (b/(ε^2))+
            P {ω | min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω} := by
  let K := sourceItoEnergyCutoffSequence H
  let hKA (n : ℕ) := sourceItoEnergyCutoffSequence_adapted F H hH n
  let hKC (n : ℕ) := sourceItoEnergyCutoffSequence_cadlag P H hc n
  let hKE (n : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n
  have hw (n : ℕ) := sourceIto_global_finite_energy_quadratic_martingale_exists hB j (K n) (hKA n) (hKC n) (hKE n)
  choose M hMA hM hMC hM2 hM0 hMean hMI hMQ using hw
  refine ⟨M,fun n => ⟨hMA n,hM n,hMC n,hM2 n,hM0 n,hMI n⟩,?_⟩
  intro m n ε b hε hb R
  let D := sourceItoDifference (K m) (K n)
  let hDA := sourceItoDifference_adapted (K m) (K n) (hKA m) (hKA n)
  let hDC := sourceItoDifference_cadlag (K m) (K n) (hKC m) (hKC n)
  have hQ := sourceIto_completed_process_difference_quadratic hB j (K m) (K n) (hKA m) (hKA n)
    (hKC m) (hKC n) (hKE m) (hKE n) (M m) (M n) (hMA m) (hMA n) (hMI m) (hMI n)
  have hDiffC : ∀ᵐ ω ∂P, Continuous (fun t => M m t ω-M n t ω) := by
    filter_upwards [hMC m,hMC n] with ω hm hn
    exact hm.sub hn
  have hA : StronglyAdapted F (sourceItoRealEnergy D) :=
    fun t => (sourceItoRealEnergy_adapted F D hDA t).stronglyMeasurable
  have hz (ω : Ω) : M m 0 ω-M n 0 ω=0 := by rw [hM0,hM0,sub_self]
  have hbound := itoSource_quadratic_maximal_bound_ae P F (fun t ω => M m t ω-M n t ω)
    (sourceItoRealEnergy D) hQ.1 hA hQ.2 hDiffC (sourceItoRealEnergy_continuous_ae P D hDC)
    (sourceItoRealEnergy_monotone_ae P D hDC) hz (sourceItoRealEnergy_zero D) hε hb R
  have he : P {ω | b ≤ sourceItoRealEnergy D R ω} ≤
      P {ω | min ((m+1 : ℕ) : ℝ≥0∞) ((n+1 : ℕ) : ℝ≥0∞) ≤ sourceItoLocalEnergy H R ω} :=
    measure_mono (sourceItoEnergyCutoff_difference_energy_event_subset H _ _ R hb)
  exact hbound.trans (add_le_add le_rfl he)

end
end ProSto.Brownian
