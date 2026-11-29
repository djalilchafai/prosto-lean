import ProSto.Martingales.ContinuousLocalCompactLeftLift
import ProSto.Brownian.WienerIntegralCompactStepLp

/-! Actual compact-path L2 classes of the finite dyadic left processes.
The generic continuous Doob estimate and derived terminal energy supply
membership; no Gaussian or compact-path moment contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_compactLeft_lintegral_bound (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖continuousLocal_compactLeftLift P M hc T n ω‖^2) ∂P ≤
      ENNReal.ofReal (4*K^4) := by
  have hI := continuousLocal_physicalLeftProcess_martingale hM K hbM T n
  have h2 := continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM T n
  have hd := sourceWiener_continuous_doob P F (continuousLocal_physicalLeftProcess M T n) hI
    (T : ℝ≥0) (continuousLocal_compactLeftLift P M hc T n)
    (fun t => (continuousLocal_compactLeftLift_ae P M hc T n).mono (fun ω hω => hω t)) h2
  rw [continuousLocal_physicalLeftProcess_terminal] at hd
  have he := continuousLocal_gridLeftEnergy_bound hM K hK hbM (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n) (T*(2 : ℕ)^n)
  exact hd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by norm_num)))

lemma continuousLocal_compactLeft_memLp (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T n : ℕ) :
    MemLp (continuousLocal_compactLeftLift P M hc T n) 2 P := by
  have hm : AEStronglyMeasurable (continuousLocal_compactLeftLift P M hc T n) P :=
    (continuousLocal_compactLeftLift_measurable P M
    (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) hc T n).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine ⟨hm.norm.pow 2,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => sq_nonneg _))).2 ?_⟩
  exact lt_of_le_of_lt (continuousLocal_compactLeft_lintegral_bound hM K hK hbM hc T n) ENNReal.ofReal_lt_top

def continuousLocal_compactLeftLp (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T n : ℕ) : Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P :=
  (continuousLocal_compactLeft_memLp hM K hK hbM hc T n).toLp _

end
end ProSto.Martingales
