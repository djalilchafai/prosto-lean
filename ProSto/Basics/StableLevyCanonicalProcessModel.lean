import ProSto.Basics.StableLevyCadlagStochasticContinuity
import ProSto.Basics.StableLevyCadlagFiniteObservationLaws
import ProSto.Basics.StableLevyCanonicalDenseTimes

/-! Canonical actual càdlàg stable Lévy model, constructed from the
derived convolution semigroup and canonical dense times. No process,
finite-dimensional law, or regularity contract is assumed as input. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCanonicalLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (ℕ → ℝ) :=
  stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 stableLevyCanonicalDenseTimes

instance stableLevyCanonicalLaw_probability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) := by
  unfold stableLevyCanonicalLaw
  infer_instance

def stableLevyCanonicalProcess (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ≥0 → (ℕ → ℝ) → ℝ :=
  stableLevyCadlagProcess α p hα hα2 hp0 hp1 stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_zero

theorem stableLevyCanonicalProcess_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    Measurable (stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t) :=
  stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense t

theorem stableLevyCanonicalProcess_isCadlag (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ → ℝ) :
    IsCadlag (fun t => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t z) :=
  stableLevyCadlagProcess_isCadlag α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense z

theorem stableLevyCanonicalProcess_zero_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevyCanonicalProcess α p hα hα2 hp0 hp1 0 =ᵐ[stableLevyCanonicalLaw α p hα hα2 hp0 hp1] (fun _ => 0) :=
  stableLevyCadlagProcess_zero_ae α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense

theorem stableLevyCanonicalProcess_increment_vector_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin k => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v j.succ) z-
      stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v j.castSucc) z)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v) (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) :=
  stableLevyCadlagProcess_increment_vector_law α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense v hv

theorem stableLevyCanonicalProcess_finite_observation_law {ι : Type*} [DecidableEq ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ι → ℝ≥0) (I : Finset ι) :
    HasLaw (fun z : ℕ → ℝ => fun j : I => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 (v j.val) z)
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 v I) (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) :=
  stableLevyCadlagProcess_finite_observation_law α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero stableLevyCanonicalDenseTimes_dense v I

end ProSto.Basics
