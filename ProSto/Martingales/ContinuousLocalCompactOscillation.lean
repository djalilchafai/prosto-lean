import Mathlib

/-! Actual continuous compact-path oscillations on closed near-diagonal
pairs. Their measurable dependence and deterministic vanishing are used
for arbitrary physical meshes, not only the countable dyadic grids. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_nearPairSet (T : ℝ≥0) (δ : ℝ) :
    Set (Icc (0 : ℝ≥0) T × Icc (0 : ℝ≥0) T) := {p | dist p.1 p.2 ≤ δ}

instance continuousLocal_nearPairCompactSpace (T : ℝ≥0) (δ : ℝ) :
    CompactSpace (continuousLocal_nearPairSet T δ) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_le continuous_dist continuous_const).isCompact

def continuousLocal_nearPairLeft (T : ℝ≥0) (δ : ℝ) :
    C(continuousLocal_nearPairSet T δ,Icc (0 : ℝ≥0) T) :=
  ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩

def continuousLocal_nearPairRight (T : ℝ≥0) (δ : ℝ) :
    C(continuousLocal_nearPairSet T δ,Icc (0 : ℝ≥0) T) :=
  ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩

def continuousLocal_compactDifferenceOperator (T : ℝ≥0) (δ : ℝ) :
    C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] C(continuousLocal_nearPairSet T δ,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (continuousLocal_nearPairLeft T δ)-
    ContinuousMap.compCLM ℝ ℝ (continuousLocal_nearPairRight T δ)

def continuousLocal_compactOscillation (T : ℝ≥0) (δ : ℝ)
    (f : C(Icc (0 : ℝ≥0) T,ℝ)) : ℝ := ‖continuousLocal_compactDifferenceOperator T δ f‖

lemma continuousLocal_compactOscillation_continuous (T : ℝ≥0) (δ : ℝ) :
    Continuous (continuousLocal_compactOscillation T δ) :=
  continuous_norm.comp (continuousLocal_compactDifferenceOperator T δ).continuous

lemma continuousLocal_compactOscillation_controls (T : ℝ≥0) (δ : ℝ)
    (f : C(Icc (0 : ℝ≥0) T,ℝ)) (s t : Icc (0 : ℝ≥0) T) (hst : dist s t ≤ δ) :
    |f s-f t| ≤ continuousLocal_compactOscillation T δ f := by
  exact (continuousLocal_compactDifferenceOperator T δ f).norm_coe_le_norm ⟨(s,t),hst⟩

lemma continuousLocal_compactOscillation_vanishes (T : ℝ≥0)
    (f : C(Icc (0 : ℝ≥0) T,ℝ)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, continuousLocal_compactOscillation T (1/(2 : ℝ)^n) f ≤ ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have hp : Tendsto (fun n : ℕ => 1/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  filter_upwards [hp.eventually (eventually_lt_nhds hδ)] with n hn
  apply (ContinuousMap.norm_le _ hε.le).2
  intro p
  have hh := hbound (lt_of_le_of_lt p.prop hn)
  change |f p.val.1-f p.val.2| ≤ ε
  simpa only [Real.dist_eq] using hh.le

end
end ProSto.Martingales
