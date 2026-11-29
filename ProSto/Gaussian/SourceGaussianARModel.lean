import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi

/-! A canonical source model for the Gaussian autoregression in
`ch-conditionnement.tex:1333–1351`. Innovations are actual iid standard
Gaussian vectors on an infinite product space; the process is defined by the
stated recursion from a deterministic initial vector. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- State space for a `d`-dimensional Gaussian autoregression. -/
abbrev SourceGaussianARState (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Canonical path space of iid standard Gaussian vector innovations. -/
abbrev SourceGaussianARPath (d : ℕ) := ℕ → SourceGaussianARState d

/-- The actual probability law of the iid standard Gaussian innovation rows. -/
noncomputable def sourceGaussianARLaw (d : ℕ) :
    Measure (SourceGaussianARPath d) :=
  Measure.infinitePi (fun _ : ℕ => stdGaussian (SourceGaussianARState d))

instance sourceGaussianARLaw_isProbability (d : ℕ) :
    IsProbabilityMeasure (sourceGaussianARLaw d) := by
  unfold sourceGaussianARLaw
  infer_instance

/-- Innovation at time `n+1`, with the source's indexing convention. -/
def sourceGaussianARInnovation (d : ℕ) (n : ℕ) :
    SourceGaussianARPath d → SourceGaussianARState d := fun ω => ω n

/-- The autoregressive process with deterministic start `y₀` and parameter
`θ`, driven by the canonical iid Gaussian innovations. -/
noncomputable def sourceGaussianARProcess (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    ℕ → SourceGaussianARPath d → SourceGaussianARState d
  | 0, _ => y₀
  | n + 1, ω => θ • sourceGaussianARProcess d θ y₀ n ω + ω n

theorem sourceGaussianARProcess_zero (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (ω : SourceGaussianARPath d) :
    sourceGaussianARProcess d θ y₀ 0 ω = y₀ := rfl

theorem sourceGaussianARProcess_recurrence (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) (ω : SourceGaussianARPath d) :
    sourceGaussianARProcess d θ y₀ (n + 1) ω =
      θ • sourceGaussianARProcess d θ y₀ n ω +
        sourceGaussianARInnovation d n ω := rfl

theorem sourceGaussianARProcess_measurable (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    Measurable (sourceGaussianARProcess d θ y₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      change Measurable (fun ω => θ • sourceGaussianARProcess d θ y₀ n ω + ω n)
      exact (ih.const_smul θ).add (measurable_pi_apply n)

theorem sourceGaussianARInnovation_measurable (d : ℕ) (n : ℕ) :
    Measurable (sourceGaussianARInnovation d n) := measurable_pi_apply n

theorem sourceGaussianARInnovation_law (d : ℕ) (n : ℕ) :
    HasLaw (sourceGaussianARInnovation d n)
      (stdGaussian (SourceGaussianARState d)) (sourceGaussianARLaw d) := by
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  change Measure.map (fun ω : SourceGaussianARPath d => ω n)
      (Measure.infinitePi (fun _ : ℕ => stdGaussian (SourceGaussianARState d))) = _
  exact Measure.infinitePi_map_eval
    (fun _ : ℕ => stdGaussian (SourceGaussianARState d)) n

theorem sourceGaussianARInnovations_iid (d : ℕ) :
    iIndepFun (sourceGaussianARInnovation d)
      (sourceGaussianARLaw d) := by
  exact iIndepFun_infinitePi (fun _ => measurable_id)

theorem sourceGaussianARInnovation_hasGaussianLaw (d : ℕ) (n : ℕ) :
    HasGaussianLaw (sourceGaussianARInnovation d n) (sourceGaussianARLaw d) := by
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  rw [(sourceGaussianARInnovation_law d n).map_eq]
  exact isGaussian_stdGaussian

theorem sourceGaussianAR_model (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    (∀ ω, sourceGaussianARProcess d θ y₀ 0 ω = y₀) ∧
    (∀ n ω, sourceGaussianARProcess d θ y₀ (n + 1) ω =
      θ • sourceGaussianARProcess d θ y₀ n ω +
        sourceGaussianARInnovation d n ω) ∧
    iIndepFun (sourceGaussianARInnovation d)
      (sourceGaussianARLaw d) ∧
    (∀ n, HasGaussianLaw (sourceGaussianARInnovation d n)
      (sourceGaussianARLaw d)) := by
  refine ⟨?_, ?_, sourceGaussianARInnovations_iid d, ?_⟩
  · intro ω
    rfl
  · intro n ω
    rfl
  · intro n
    exact sourceGaussianARInnovation_hasGaussianLaw d n

end ProSto.Gaussian
