import ProSto.Martingales.ContinuousLocalAdaptedContinuousLeftLimit

/-! Fixed-time L2 limits obtained by evaluating the actual compact-path
completion. Equality with an actual original-space process is used only as
an internal transport interface, not as a primitive source assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_compactEvaluation_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℕ) (t : Icc (0 : ℝ≥0) (T : ℝ≥0))
    (f : ℕ → Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P)
    (Z : Lp C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) 2 P)
    (hZ : Tendsto f atTop (𝓝 Z)) (R : Ω → ℝ)
    (he : R =ᵐ[P] fun ω => (Z : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t) :
    MemLp R 2 P ∧ Tendsto (fun n => eLpNorm
      ((fun ω => (f n : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)-R) 2 P) atTop (𝓝 0) := by
  let e : C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hz : (e.compLpL 2 P Z : Ω → ℝ) =ᵐ[P] R := by
    filter_upwards [e.coeFn_compLpL Z,he] with ω hω hr
    exact hω.trans hr.symm
  refine ⟨(Lp.memLp (e.compLpL 2 P Z)).ae_eq hz,?_⟩
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun n => e.compLpL 2 P (f n)) (e.compLpL 2 P Z)).1
      ((e.compLpL 2 P).continuous.tendsto Z |>.comp hZ)
  have hn (n : ℕ) : eLpNorm ((e.compLpL 2 P (f n) : Ω → ℝ)-
      (e.compLpL 2 P Z : Ω → ℝ)) 2 P=
      eLpNorm ((fun ω => (f n : Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)-R) 2 P := by
    apply eLpNorm_congr_ae
    exact (e.coeFn_compLpL (f n)).sub hz
  simpa only [hn] using hh

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_physicalLeft_fixedTime_L2_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℕ) (t : Icc (0 : ℝ≥0) (T : ℝ≥0)) (R : Ω → ℝ)
    (he : R =ᵐ[P] fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc T :
      Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t) :
    MemLp R 2 P ∧ Tendsto (fun n => eLpNorm
      (continuousLocal_physicalLeftProcess M T n t-R) 2 P) atTop (𝓝 0) := by
  obtain ⟨hr,hl⟩ := continuousLocal_compactEvaluation_limit P T t
    (continuousLocal_compactLeftLp hM K hK hbM hc T)
    (continuousLocal_compactLeftLimit hM K hK hbM hc T)
    (continuousLocal_compactLeftLimit_tendsto hM K hK hbM hc T) R he
  refine ⟨hr,?_⟩
  have hn (n : ℕ) : eLpNorm
      ((fun ω => (continuousLocal_compactLeftLp hM K hK hbM hc T n :
        Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t)-R) 2 P=
      eLpNorm (continuousLocal_physicalLeftProcess M T n t-R) 2 P := by
    apply eLpNorm_congr_ae
    filter_upwards [(continuousLocal_compactLeft_memLp hM K hK hbM hc T n).coeFn_toLp,
      continuousLocal_compactLeftLift_ae P M hc T n] with ω hω hg
    change (continuousLocal_compactLeftLp hM K hK hbM hc T n :
      Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω=continuousLocal_compactLeftLift P M hc T n ω at hω
    change (continuousLocal_compactLeftLp hM K hK hbM hc T n :
      Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω t-R ω=
      continuousLocal_physicalLeftProcess M T n t ω-R ω
    rw [hω,hg t]
  simpa only [hn] using hl

end
end ProSto.Martingales
