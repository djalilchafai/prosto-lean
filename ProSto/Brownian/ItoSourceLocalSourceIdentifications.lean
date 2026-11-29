import ProSto.Brownian.ItoSourceLocalHorizonCompatibility
import ProSto.Brownian.ItoSourceGlobalWienerIdentification
import ProSto.Brownian.ItoSourceQuadraticFullSourceBridge

/-! The actual chosen local integral recovers finite-horizon L2/isometry,
global expected-energy martingales, the actual deterministic Wiener
integral, and the printed quadratic stochastic-sum example. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoLocalIntegral_memLp
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    MemLp (sourceItoLocalIntegral hB j H hH hc T) 2 P :=
  (Lp.memLp (sourceItoIntegralLp hB j H hH hc T hE)).ae_eq
    (sourceItoLocalIntegral_horizon_class hB j H hH hc T hE).symm

lemma sourceItoLocalIntegral_isometry
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    (∫ ω, (sourceItoLocalIntegral hB j H hH hc T ω)^2 ∂P)=
      ∫ p : ℝ × Ω, (H (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P T := by
  calc
    _ = ∫ ω, ((sourceItoIntegralLp hB j H hH hc T hE : Lp ℝ 2 P) ω)^2 ∂P :=
      integral_congr_ae ((sourceItoLocalIntegral_horizon_class hB j H hH hc T hE).fun_comp (fun x : ℝ => x^2))
    _ = _ := sourceItoIntegralLp_isometry hB j H hH hc T hE

lemma sourceItoLocalIntegral_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hE : ItoSourceLocallyFiniteExpectedEnergy P H) :
    Martingale (sourceItoLocalIntegral hB j H hH hc) F P := by
  obtain ⟨G,hGA,hGM,hGC,hG2,hG0,hGmean,hGI,hGvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hB j H hH hc hE
  apply hGM.congr (sourceItoLocalIntegral_adapted hB j H hH hc)
  intro t
  exact (hGI t).trans (sourceItoLocalIntegral_global_class hB j H hH hc hE t).symm

lemma sourceItoLocalIntegral_Wiener
    (hB : IsSourceFilteredBrownian d P F B) (j : Fin d)
    (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
    sourceItoLocalIntegral (sourceItoFromZeroBrownian hB) j (sourceItoDeterministicProcess h)
      (sourceItoDeterministicProcess_adapted F h) (sourceItoDeterministicProcess_cadlag P h hc) T =ᵐ[P]
      (sourceWienerIntegral P (fun t ω => B t ω j) hscalar (sourceItoDeterministicTimeVector h hc T) : Ω → ℝ) := by
  have hh := sourceItoLocalIntegral_horizon_class (sourceItoFromZeroBrownian hB) j
    (sourceItoDeterministicProcess h) (sourceItoDeterministicProcess_adapted F h)
    (sourceItoDeterministicProcess_cadlag P h hc) T (sourceItoDeterministicProcess_finite_energy P h hc T)
  rw [sourceIto_deterministic_cadlag_Wiener hB j h hc T] at hh
  exact hh

lemma sourceItoLocalIntegral_quadratic
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    sourceItoLocalIntegral (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
      (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T =ᵐ[P] sourceQuadraticIto B T :=
  (sourceItoLocalIntegral_horizon_class (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
    (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T (itoSourceQuadratic_finite_energy hB T)).trans
    (sourceItoIntegralLp_quadratic_ae hB T)

end
end ProSto.Brownian
