import ProSto.Basics.StableLevyCountableProjectiveTightness
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A derived countable real Kolmogorov extension theorem. An actual
probability law is extracted from the tight finite extensions and all
finite-coordinate laws are recovered exactly. The stable process family
will supply projectivity separately from its convolution semigroup. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_projective_limit_exists
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ)))) :
    ∃ Q : ProbabilityMeasure (ℕ → ℝ),
      IsProjectiveLimit (Q : Measure (ℕ → ℝ)) (fun I => (P I : Measure (I → ℝ))) := by
  let μ := stableLevyCountableFiniteExtension P
  have ht := stableLevyCountableFiniteExtension_tight P hP
  have hset : {((ν : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | ν ∈ Set.range μ} =
      Set.range (fun n => (μ n : Measure (ℕ → ℝ))) := by
    ext ν
    constructor
    · rintro ⟨Q,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,⟨n,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (hset.symm ▸ ht)
  obtain ⟨Q,_,φ,hφ,hconv⟩ := hc.tendsto_subseq
    (fun n => subset_closure (show μ n ∈ Set.range μ from ⟨n,rfl⟩))
  refine ⟨Q,fun I => ?_⟩
  have hrest : Continuous (I.restrict : (ℕ → ℝ) → (I → ℝ)) :=
    continuous_pi (fun i => continuous_apply i.val)
  have hq : Tendsto (fun n => (μ (φ n)).map I.restrict) atTop (𝓝 (Q.map I.restrict)) := by
    have hh := (ProbabilityMeasure.continuous_map hrest).continuousAt.tendsto.comp hconv
    simpa only [Function.comp_def] using hh
  have hconst : Tendsto (fun n => (μ (φ n)).map I.restrict) atTop (𝓝 (P I)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually
      (stableLevyCountableFiniteExtension_projection_eventually P hP I)] with n hn
    apply Subtype.ext
    exact hn.symm
  have heq : Q.map I.restrict = P I := tendsto_nhds_unique hq hconst
  exact congrArg (fun ν : ProbabilityMeasure (I → ℝ) => (ν : Measure (I → ℝ))) heq

def stableLevyCountableProjectiveLimit
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ)))) :
    ProbabilityMeasure (ℕ → ℝ) := (stableLevy_countable_projective_limit_exists P hP).choose

theorem stableLevyCountableProjectiveLimit_projection
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ)))) :
    IsProjectiveLimit (stableLevyCountableProjectiveLimit P hP : Measure (ℕ → ℝ))
      (fun I => (P I : Measure (I → ℝ))) :=
  (stableLevy_countable_projective_limit_exists P hP).choose_spec

end ProSto.Basics
