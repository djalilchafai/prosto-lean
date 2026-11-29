import ProSto.Brownian.PreBrownianNormalProduct
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Literal archived assertion at ch-rappels.tex:495–501.
Independence and a uniform fourth-moment bound do not imply uncentered
averages tend to zero. The actual sequence X_n=1 on a constructed probability
space satisfies every displayed premise and has averages identically one
for n>0. A corrected centered independent-variable theorem is a separate
remaining obligation; this module claims only the source counterexample. -/
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

abbrev ArchivedL4Sample := ProSto.Brownian.PreBrownianNormalSample
abbrev archivedL4Measure := ProSto.Brownian.preBrownianNormalProduct

def archivedL4ConstantSequence (_ : ℕ) (_ : ArchivedL4Sample) : ℝ := 1

def archivedL4ConstantAverage (n : ℕ) (ω : ArchivedL4Sample) : ℝ :=
  (∑ k ∈ Finset.range n, archivedL4ConstantSequence (k+1) ω)/(n:ℝ)

theorem archivedL4ConstantSequence_independent :
    iIndepFun archivedL4ConstantSequence archivedL4Measure := by
  change iIndepFun (fun (_ : ℕ) (_ : ProSto.Brownian.PreBrownianNormalSample) => (1:ℝ))
    ProSto.Brownian.preBrownianNormalProduct
  exact ProSto.Brownian.preBrownianNormalProduct_independent.comp
    (fun (_ : ℕ) (_ : ℝ) => (1:ℝ)) (fun _ => measurable_const)

theorem archivedL4ConstantSequence_memLp (n : ℕ) :
    MemLp (archivedL4ConstantSequence n) 4 archivedL4Measure := by
  exact memLp_const 1

theorem archivedL4ConstantSequence_fourth_moment (n : ℕ) :
    (∫ ω, (archivedL4ConstantSequence n ω)^4 ∂archivedL4Measure)=1 := by
  simp [archivedL4ConstantSequence]

theorem archivedL4ConstantAverage_eq_one (n : ℕ) (hn : n ≠ 0) (ω : ArchivedL4Sample) :
    archivedL4ConstantAverage n ω=1 := by
  simp [archivedL4ConstantAverage,archivedL4ConstantSequence,hn]

theorem archivedL4ConstantAverage_not_ae_zero :
    ¬ (∀ᵐ ω ∂archivedL4Measure,
      Tendsto (fun n => archivedL4ConstantAverage n ω) atTop (𝓝 0)) := by
  intro h
  obtain ⟨ω,hω⟩ := h.exists
  have h1 : Tendsto (fun n => archivedL4ConstantAverage n ω) atTop (𝓝 1) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    exact (archivedL4ConstantAverage_eq_one n hn ω).symm
  have hbad := tendsto_nhds_unique hω h1
  norm_num at hbad

theorem archivedL4ConstantAverage_moment_not_bigO :
    ¬ IsBigO atTop (fun n => ∫ ω, (archivedL4ConstantAverage n ω)^4 ∂archivedL4Measure)
      (fun n : ℕ => 1/(n:ℝ)^2) := by
  intro h
  have hden : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh := hi.pow 2
    simpa only [one_div,inv_pow,zero_pow (by norm_num : (2:ℕ)≠0)] using hh
  have h0 := h.trans_tendsto hden
  have h1 : Tendsto (fun n => ∫ ω, (archivedL4ConstantAverage n ω)^4 ∂archivedL4Measure)
      atTop (𝓝 1) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    simp [archivedL4ConstantAverage_eq_one n hn]
  have hbad := tendsto_nhds_unique h0 h1
  norm_num at hbad

/-- The literal archived premises coexist with failure of both claimed conclusions. -/
theorem archived_uncentered_L4_source_counterexample :
    iIndepFun archivedL4ConstantSequence archivedL4Measure ∧
    (∀ n, MemLp (archivedL4ConstantSequence n) 4 archivedL4Measure) ∧
    (∀ n, (∫ ω, (archivedL4ConstantSequence n ω)^4 ∂archivedL4Measure)≤1) ∧
    ¬ (∀ᵐ ω ∂archivedL4Measure,Tendsto (fun n => archivedL4ConstantAverage n ω) atTop (𝓝 0)) ∧
    ¬ IsBigO atTop (fun n => ∫ ω, (archivedL4ConstantAverage n ω)^4 ∂archivedL4Measure)
      (fun n : ℕ => 1/(n:ℝ)^2) :=
  ⟨archivedL4ConstantSequence_independent,archivedL4ConstantSequence_memLp,
    fun n => (archivedL4ConstantSequence_fourth_moment n).le,
    archivedL4ConstantAverage_not_ae_zero,archivedL4ConstantAverage_moment_not_bigO⟩

end ProSto.Basics
