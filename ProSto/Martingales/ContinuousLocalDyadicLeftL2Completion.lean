import ProSto.Martingales.ContinuousLocalDyadicLeftEnergyCauchy
import Mathlib.MeasureTheory.Function.L2Space

/-! Genuine terminal L2 classes and completion for the actual dyadic left
sums of an arbitrary bounded true martingale with AE continuous paths.
Neither Cauchyness nor a limiting integral/bracket is an input contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_physicalTerminalLeft_memLp_two (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T n : ℕ) :
    MemLp (continuousLocal_physicalTerminalLeftSum M T n) 2 P :=
  continuousLocal_gridTransform_memLp hM (continuousLocal_physicalDyadicTime n)
    (continuousLocal_physicalDyadicTime_mono n)
    (fun i => M (continuousLocal_physicalDyadicTime n i)) (fun i => hM.stronglyMeasurable _)
    K K hK hK hbM (hbM.mono (fun ω hω i => hω _)) (T*(2 : ℕ)^n)

def continuousLocal_physicalTerminalLeftLp (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T n : ℕ) : Lp ℝ 2 P :=
  (continuousLocal_physicalTerminalLeft_memLp_two hM K hK hbM T n).toLp _

lemma continuousLocal_physicalTerminalLeftLp_ae (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T n : ℕ) :
    (continuousLocal_physicalTerminalLeftLp hM K hK hbM T n : Ω → ℝ) =ᵐ[P]
      continuousLocal_physicalTerminalLeftSum M T n :=
  (continuousLocal_physicalTerminalLeft_memLp_two hM K hK hbM T n).coeFn_toLp

lemma continuousLocal_physicalTerminalLeftLp_norm_sq (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) (T i j : ℕ) :
    ‖continuousLocal_physicalTerminalLeftLp hM K hK hbM T i-
      continuousLocal_physicalTerminalLeftLp hM K hK hbM T j‖^2=
      ∫ ω, (continuousLocal_physicalTerminalLeftSum M T i ω-
        continuousLocal_physicalTerminalLeftSum M T j ω)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (continuousLocal_physicalTerminalLeftLp hM K hK hbM T i)
      (continuousLocal_physicalTerminalLeftLp hM K hK hbM T j),
    continuousLocal_physicalTerminalLeftLp_ae hM K hK hbM T i,
    continuousLocal_physicalTerminalLeftLp_ae hM K hK hbM T j] with ω hsub hi hj
  simp only [Pi.sub_apply] at hsub
  rw [hsub,hi,hj]
  ring

 theorem continuousLocal_physicalTerminalLeftLp_cauchy (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    CauchySeq (continuousLocal_physicalTerminalLeftLp hM K hK hbM T) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (continuousLocal_physicalLeft_energy_cauchy hM K hK hbM hc T
    (ε^2) (sq_pos_of_pos hε))
  refine ⟨N,?_⟩
  intro i hi j hj
  rcases le_total i j with hij|hji
  · have he : i+(j-i)=j := by omega
    have hm := hN i hi (j-i)
    rw [he] at hm
    rw [← continuousLocal_physicalTerminalLeftLp_norm_sq hM K hK hbM T j i] at hm
    have hd : dist (continuousLocal_physicalTerminalLeftLp hM K hK hbM T j)
        (continuousLocal_physicalTerminalLeftLp hM K hK hbM T i) < ε := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (continuousLocal_physicalTerminalLeftLp hM K hK hbM T j-
        continuousLocal_physicalTerminalLeftLp hM K hK hbM T i)]
    simpa only [dist_comm] using hd
  · have he : j+(i-j)=i := by omega
    have hm := hN j hj (i-j)
    rw [he] at hm
    rw [← continuousLocal_physicalTerminalLeftLp_norm_sq hM K hK hbM T i j] at hm
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (continuousLocal_physicalTerminalLeftLp hM K hK hbM T i-
      continuousLocal_physicalTerminalLeftLp hM K hK hbM T j)]

/-- An actual L2 limit exists on the original probability space. This is
terminal completion only; process/bracket construction remains separate. -/
theorem continuousLocal_physicalTerminalLeftLp_exists_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    ∃ Z : Lp ℝ 2 P, Tendsto (continuousLocal_physicalTerminalLeftLp hM K hK hbM T) atTop (𝓝 Z) :=
  cauchySeq_tendsto_of_complete (continuousLocal_physicalTerminalLeftLp_cauchy hM K hK hbM hc T)

end
end ProSto.Martingales
