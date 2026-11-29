import ProSto.Martingales.ContinuousLocalCompactLeftLp

/-! Genuine continuous Doob control of compact-path differences by actual
terminal L2 differences, for arbitrary bounded true martingales. No compact
Cauchy or uniform approximation assertion is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

theorem continuousLocal_compactLeftLp_difference_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T m n : ℕ) :
    ‖continuousLocal_compactLeftLp hM K hK hbM hc T m-continuousLocal_compactLeftLp hM K hK hbM hc T n‖ ≤
      2*‖continuousLocal_physicalTerminalLeftLp hM K hK hbM T m-
        continuousLocal_physicalTerminalLeftLp hM K hK hbM T n‖ := by
  let X : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) :=
    continuousLocal_compactLeftLift P M hc T m-continuousLocal_compactLeftLift P M hc T n
  let I : ℝ≥0 → Ω → ℝ := continuousLocal_physicalLeftProcess M T m-continuousLocal_physicalLeftProcess M T n
  have hXm := continuousLocal_compactLeft_memLp hM K hK hbM hc T m
  have hXn := continuousLocal_compactLeft_memLp hM K hK hbM hc T n
  have hX : MemLp X 2 P := hXm.sub hXn
  have hI : Martingale I F P := (continuousLocal_physicalLeftProcess_martingale hM K hbM T m).sub
    (continuousLocal_physicalLeftProcess_martingale hM K hbM T n)
  have h2 (t : ℝ≥0) : MemLp (I t) 2 P :=
    (continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM T m t).sub
      (continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM T n t)
  have hpath : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0), X ω t=I t ω := by
    filter_upwards [continuousLocal_compactLeftLift_ae P M hc T m,
      continuousLocal_compactLeftLift_ae P M hc T n] with ω hm hn
    intro t
    change continuousLocal_compactLeftLift P M hc T m ω t-continuousLocal_compactLeftLift P M hc T n ω t=
      continuousLocal_physicalLeftProcess M T m t ω-continuousLocal_physicalLeftProcess M T n t ω
    rw [hm t,hn t]
  have hd := sourceWiener_continuous_doob P F I hI (T : ℝ≥0) X
    (fun t => hpath.mono (fun ω hω => hω t)) h2
  have hiX := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
  have heReal := ofReal_integral_eq_lintegral_ofReal hiX (Eventually.of_forall (fun ω => sq_nonneg ‖X ω‖))
  rw [← heReal] at hd
  have hbi := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4*(∫ ω, (I (T : ℝ≥0) ω)^2 ∂P))).1 hd
  have hterm : (∫ ω, (I (T : ℝ≥0) ω)^2 ∂P)=
      ‖continuousLocal_physicalTerminalLeftLp hM K hK hbM T m-
        continuousLocal_physicalTerminalLeftLp hM K hK hbM T n‖^2 := by
    change (∫ ω, (continuousLocal_physicalLeftProcess M T m (T : ℝ≥0) ω-
      continuousLocal_physicalLeftProcess M T n (T : ℝ≥0) ω)^2 ∂P)=_
    rw [continuousLocal_physicalLeftProcess_terminal,continuousLocal_physicalLeftProcess_terminal]
    exact (continuousLocal_physicalTerminalLeftLp_norm_sq hM K hK hbM T m n).symm
  have hcompact : (∫ ω, ‖X ω‖^2 ∂P)=
      ‖continuousLocal_compactLeftLp hM K hK hbM hc T m-continuousLocal_compactLeftLp hM K hK hbM hc T n‖^2 := by
    have hh := (sourceWiener_memLp_norm_sq P X hX).trans (congrArg
      (fun f : Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P => ‖f‖^2) (MemLp.toLp_sub hXm hXn))
    simpa only [X,continuousLocal_compactLeftLp] using hh
  rw [hterm,hcompact] at hbi
  nlinarith [norm_nonneg (continuousLocal_compactLeftLp hM K hK hbM hc T m-
    continuousLocal_compactLeftLp hM K hK hbM hc T n),
    norm_nonneg (continuousLocal_physicalTerminalLeftLp hM K hK hbM T m-
      continuousLocal_physicalTerminalLeftLp hM K hK hbM T n)]

end
end ProSto.Martingales
