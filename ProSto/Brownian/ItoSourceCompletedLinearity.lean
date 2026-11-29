import ProSto.Brownian.ItoSourceDyadicLinearOperations
import ProSto.Brownian.ItoSourceFiniteEnergyIntegral

/-! Completed Itô subtraction is derived from actual common-refined
finite sums and their proved L2 limits. The difference input's source
adaptation, càdlàg property and finite expected energy are derived. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ}

def sourceItoDifference (H K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := H t ω-K t ω

lemma sourceItoDifference_adapted (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K) :
    Adapted F (sourceItoDifference H K) := fun t => (hH t).sub (hK t)

lemma sourceItoDifference_cadlag (H K : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoDifference H K t ω) := by
  filter_upwards [hc,hkc] with ω hω hkω
  exact hω.continuous_comp₂ hkω continuous_sub

lemma sourceItoDifference_expectedEnergy_finite (H K : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) (hKE : itoSourceExpectedEnergy P K T < ∞) :
    itoSourceExpectedEnergy P (sourceItoDifference H K) T < ∞ := by
  have hHm (t : ℝ≥0) := (hH t).mono (F.le t) le_rfl
  have hKm (t : ℝ≥0) := (hK t).mono (F.le t) le_rfl
  have hD := sourceItoDifference_adapted H K hH hK
  have hDc := sourceItoDifference_cadlag H K hc hkc
  apply (itoSourceExpectedEnergy_iff_memLp P _ (fun t => (hD t).mono (F.le t) le_rfl) hDc T).mpr
  exact ((itoSourceExpectedEnergy_iff_memLp P H hHm hc T).mp hE).sub
    ((itoSourceExpectedEnergy_iff_memLp P K hKm hkc T).mp hKE)

theorem sourceItoIntegralLp_sub {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) (hKE : itoSourceExpectedEnergy P K T < ∞) :
    sourceItoIntegralLp hB j (sourceItoDifference H K) (sourceItoDifference_adapted H K hH hK)
      (sourceItoDifference_cadlag H K hc hkc) T
      (sourceItoDifference_expectedEnergy_finite H K hH hK hc hkc T hE hKE) =
    sourceItoIntegralLp hB j H hH hc T hE-sourceItoIntegralLp hB j K hK hkc T hKE := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  obtain ⟨b,M,hM,hb,hJ⟩ := sourceItoIntegralLp_approximation hB j K hK hkc T hKE
  let c (n : ℕ) := (a n).commonDifference (b n)
  have hLM : ((L-M : Lp ℝ 2 (itoSourceTimeProbability P T)) : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => sourceItoDifference H K (Real.toNNReal p.1) p.2) := by
    filter_upwards [Lp.coeFn_sub L M,hL,hM] with p hp hLp hMp
    rw [hp]
    change L p-M p=H (Real.toNNReal p.1) p.2-K (Real.toNNReal p.1) p.2
    rw [hLp,hMp]
  have hcTime : Tendsto (fun n => (c n).timeLp) atTop (𝓝 (L-M)) := by
    simpa only [c,ItoSourceDyadicElement.commonDifference_timeLp] using ha.sub hb
  have hcInt : Tendsto (fun n => (c n).integralLp hB j) atTop
      (𝓝 (sourceItoIntegralLp hB j H hH hc T hE-sourceItoIntegralLp hB j K hK hkc T hKE)) := by
    simpa only [c,ItoSourceDyadicElement.commonDifference_integralLp] using hI.sub hJ
  exact (sourceItoIntegralLp_unique hB j (sourceItoDifference H K) (sourceItoDifference_adapted H K hH hK)
    (sourceItoDifference_cadlag H K hc hkc) T
    (sourceItoDifference_expectedEnergy_finite H K hH hK hc hkc T hE hKE)
    c (L-M) _ hLM hcTime hcInt).symm

def sourceItoScaledProcess (r : ℝ) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := r*H t ω

lemma sourceItoScaledProcess_adapted (r : ℝ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) :
    Adapted F (sourceItoScaledProcess r H) := fun t => (hH t).const_mul r

lemma sourceItoScaledProcess_cadlag (r : ℝ) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => sourceItoScaledProcess r H t ω) := by
  filter_upwards [hc] with ω hω
  change IsCadlag (r • (fun t => H t ω))
  exact hω.const_smul r

lemma sourceItoScaledProcess_expectedEnergy_finite (r : ℝ) (H : ℝ≥0 → Ω → ℝ)
    (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) :
    itoSourceExpectedEnergy P (sourceItoScaledProcess r H) T < ∞ := by
  have hHm (t : ℝ≥0) := (hH t).mono (F.le t) le_rfl
  have hS := sourceItoScaledProcess_adapted r H hH
  apply (itoSourceExpectedEnergy_iff_memLp P _ (fun t => (hS t).mono (F.le t) le_rfl)
    (sourceItoScaledProcess_cadlag r H hc) T).mpr
  exact ((itoSourceExpectedEnergy_iff_memLp P H hHm hc T).mp hE).const_mul r

theorem sourceItoIntegralLp_smul {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (r : ℝ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) :
    sourceItoIntegralLp hB j (sourceItoScaledProcess r H) (sourceItoScaledProcess_adapted r H hH)
      (sourceItoScaledProcess_cadlag r H hc) T (sourceItoScaledProcess_expectedEnergy_finite r H hH hc T hE) =
    r • sourceItoIntegralLp hB j H hH hc T hE := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  let b (n : ℕ) := (a n).scale r
  have hSL : ((r • L : Lp ℝ 2 (itoSourceTimeProbability P T)) : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
      (fun p => sourceItoScaledProcess r H (Real.toNNReal p.1) p.2) := by
    filter_upwards [Lp.coeFn_smul r L,hL] with p hp hLp
    rw [hp]
    change r*L p=r*H (Real.toNNReal p.1) p.2
    rw [hLp]
  have hbTime : Tendsto (fun n => (b n).timeLp) atTop (𝓝 (r • L)) := by
    simpa only [b,ItoSourceDyadicElement.scale_timeLp] using ha.const_smul r
  have hbInt : Tendsto (fun n => (b n).integralLp hB j) atTop
      (𝓝 (r • sourceItoIntegralLp hB j H hH hc T hE)) := by
    simpa only [b,ItoSourceDyadicElement.scale_integralLp] using hI.const_smul r
  exact (sourceItoIntegralLp_unique hB j (sourceItoScaledProcess r H) (sourceItoScaledProcess_adapted r H hH)
    (sourceItoScaledProcess_cadlag r H hc) T (sourceItoScaledProcess_expectedEnergy_finite r H hH hc T hE)
    b (r • L) _ hSL hbTime hbInt).symm

/-- This source input is exactly the ordinary pointwise sum. Its spelling
as a difference of a scalar multiple keeps the derived domain proofs explicit. -/
def sourceItoSum (H K : ℝ≥0 → Ω → ℝ) := sourceItoDifference H (sourceItoScaledProcess (-1) K)

lemma sourceItoSum_apply (H K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sourceItoSum H K t ω=H t ω+K t ω := by
  simp [sourceItoSum,sourceItoDifference,sourceItoScaledProcess]

theorem sourceItoIntegralLp_add {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (T : ℝ≥0) (hE : itoSourceExpectedEnergy P H T < ∞) (hKE : itoSourceExpectedEnergy P K T < ∞) :
    let hN := sourceItoScaledProcess_adapted (-1) K hK
    let hcN := sourceItoScaledProcess_cadlag (-1) K hkc
    let hEN := sourceItoScaledProcess_expectedEnergy_finite (-1) K hK hkc T hKE
    sourceItoIntegralLp hB j (sourceItoSum H K) (sourceItoDifference_adapted H _ hH hN)
      (sourceItoDifference_cadlag H _ hc hcN) T
      (sourceItoDifference_expectedEnergy_finite H _ hH hN hc hcN T hE hEN) =
    sourceItoIntegralLp hB j H hH hc T hE+sourceItoIntegralLp hB j K hK hkc T hKE := by
  dsimp only [sourceItoSum]
  rw [sourceItoIntegralLp_sub hB j H (sourceItoScaledProcess (-1) K) hH
    (sourceItoScaledProcess_adapted (-1) K hK) hc (sourceItoScaledProcess_cadlag (-1) K hkc)
    T hE (sourceItoScaledProcess_expectedEnergy_finite (-1) K hK hkc T hKE),
    sourceItoIntegralLp_smul hB j (-1) K hK hkc T hKE]
  simp only [neg_one_smul,sub_neg_eq_add]

end
end ProSto.Brownian
