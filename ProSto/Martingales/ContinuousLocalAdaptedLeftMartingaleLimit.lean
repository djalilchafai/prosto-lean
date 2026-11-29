import ProSto.Martingales.ContinuousLocalMartingaleL2Closure
import ProSto.Martingales.ContinuousLocalGlobalDyadicLeftMartingale

/-! An actual original-filtration continuous martingale limit of physical
dyadic left sums. All convergence, adaptation and path continuity follow
from primitive bounded continuous martingale data. This is a construction
stage; generic bracket existence and all-mesh identification are separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_adaptedLeft_martingale_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ u k) ∧
      Martingale (continuousLocal_dyadicLeftLiminf M u) F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => continuousLocal_dyadicLeftLiminf M u t ω)) ∧
      (∀ ω, continuousLocal_dyadicLeftLiminf M u 0 ω=0) ∧
      (∀ t, MemLp (continuousLocal_dyadicLeftLiminf M u t) 2 P) ∧
      (∀ t, Tendsto (fun n => eLpNorm (continuousLocal_globalDyadicLeft M n t-
        continuousLocal_dyadicLeftLiminf M u t) 2 P) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ t : Icc (0 : ℝ≥0) (T : ℝ≥0),
        Tendsto (fun k => continuousLocal_globalDyadicLeft M (u k) t ω) atTop
          (𝓝 (continuousLocal_dyadicLeftLiminf M u t ω)) := by
  obtain ⟨u,hu,hadapt,hcont,hzero,hdata⟩ :=
    continuousLocal_adapted_continuousLeft_limit hM K hK hbM hc
  have hfixed (t : ℝ≥0) : MemLp (continuousLocal_dyadicLeftLiminf M u t) 2 P ∧
      Tendsto (fun n => eLpNorm (continuousLocal_globalDyadicLeft M n t-
        continuousLocal_dyadicLeftLiminf M u t) 2 P) atTop (𝓝 0) := by
    let T := Nat.ceil (t : ℝ)
    have ht : t ≤ (T : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    let q : Icc (0 : ℝ≥0) (T : ℝ≥0) := ⟨t,⟨bot_le,ht⟩⟩
    have he : continuousLocal_dyadicLeftLiminf M u t =ᵐ[P]
        (fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc T :
          Ω → C(Icc (0 : ℝ≥0) (T : ℝ≥0),ℝ)) ω q) :=
      hdata.mono (fun ω hω => (hω T q).1)
    obtain ⟨h2,hl⟩ := continuousLocal_physicalLeft_fixedTime_L2_limit hM K hK hbM hc T q
      (continuousLocal_dyadicLeftLiminf M u t) he
    refine ⟨h2,?_⟩
    have hn (n : ℕ) := continuousLocal_globalDyadicLeft_on_horizon M n T t ht
    simpa only [hn] using hl
  have hmart : Martingale (continuousLocal_dyadicLeftLiminf M u) F P :=
    continuousLocal_martingale_of_fixedTime_L2 P F (continuousLocal_globalDyadicLeft M)
      (continuousLocal_dyadicLeftLiminf M u)
      (continuousLocal_globalDyadicLeft_martingale hM K hbM)
      (continuousLocal_globalDyadicLeft_memLp_two hM K hK hbM)
      hadapt (fun t => (hfixed t).1) (fun t => (hfixed t).2)
  refine ⟨u,hu,hmart,hcont,hzero,(fun t => (hfixed t).1),(fun t => (hfixed t).2),?_⟩
  filter_upwards [hdata] with ω hω
  intro T t
  simpa only [(hω T t).1] using (hω T t).2

end
end ProSto.Martingales
