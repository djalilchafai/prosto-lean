import ProSto.Basics.ConvergenceRelationsAssembly
import ProSto.Basics.SourceConvergenceModeDefinitions
import ProSto.Basics.SourceConvergenceConverses
import ProSto.Basics.CVduiSourceTheorem
import ProSto.Basics.CVduiBorelCantelliSubsequence
import ProSto.Basics.SourceIntegrabilityTails
import ProSto.Basics.SourceAlmostSureConvergenceDefinition
import ProSto.Basics.LpConvergenceOrder

/-! # The TikZ convergence diagram of `ch-rappels.tex`, lines 1097–1144

Real random variables `Xₙ` (`n ∈ ℕ`) and `Z` on one probability space `(Ω, P)`,
all measurable. Five vertices (CV p.s., CV en probabilité, CV `L¹`, CV `Lᵖ`
with `p > 1`, CV en loi), four solid arrows and four dashed partial converses
(labels `(|Xₙ|ᵖ)` u.i., `(Xₙ)` u.i., sous-suite, limite constante).

Mean convergence of order `p` is taken as in the source definition (lines 181–184):
`(Xₙ)` and `X` in `Lᵖ` and `E(|Xₙ - X|ᵖ) → 0`; this is `SourceDiagramMeanConverges`.
Uniform integrability is the source definition (i) `SourceUIDefinition`
(`lim_{R→∞} sup_n E(|Yₙ| 1_{|Yₙ| ≥ R}) = 0`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean convergence of order `p` of the source: all `Xₙ` and `X` lie in `Lᵖ`
and the `Lᵖ` norm of the error tends to `0`. -/
def SourceDiagramMeanConverges (P : Measure Ω) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (p : ℝ) : Prop :=
  (∀ n, MemLp (X n) (ENNReal.ofReal p) P) ∧ MemLp Z (ENNReal.ofReal p) P ∧
    SourceMeanOrderConverges P X Z p

private lemma eLpNorm_eq_root (P : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂P) ^ (1 / p) := by
  simpa only [ENNReal.toReal_ofReal hp.le, enorm_eq_nnnorm] using
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable

private lemma mean_iff_eLpNorm (P : Measure Ω) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) {p : ℝ} (hp : 0 < p) :
    SourceMeanOrderConverges P X Z p ↔
      Tendsto (fun n => eLpNorm (X n - Z) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  unfold SourceMeanOrderConverges
  simp only [fun n => eLpNorm_eq_root P (X n - Z) ((hX n).sub hZ) hp, Pi.sub_apply]

private lemma prob_real_iff (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    SourceProbabilityConverges P X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - Z ω|}) atTop (𝓝 0) :=
  (source_probability_convergence_definition P X Z).1

private lemma nnnorm_abs_rpow (x p : ℝ) : ‖|x| ^ p‖₊ = ‖x‖₊ ^ p := by
  ext
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]

/-- Vertices (lines 1099–1104). On one probability space, with measurable real
variables: convergence in probability is `P(|Xₙ-Z| ≥ ε) → 0` for every `ε > 0`;
for every `p ≥ 1` (in particular `p = 1` and `p > 1`), mean convergence of order `p`
is `Xₙ, Z ∈ Lᵖ` and `E(|Xₙ-Z|ᵖ) → 0`; almost sure convergence
`P(lim Xₙ = Z) = 1` is `∀ᵐ ω, Xₙ(ω) → Z(ω)`; convergence in law is
`E f(Xₙ) → E f(Z)` for every bounded continuous `f`. -/
theorem source_diagram_vertices (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    (SourceProbabilityConverges P X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - Z ω|}) atTop (𝓝 0)) ∧
    (∀ p : ℝ, 1 ≤ p → (SourceDiagramMeanConverges P X Z p ↔
      (∀ n, MemLp (X n) (ENNReal.ofReal p) P) ∧ MemLp Z (ENNReal.ofReal p) P ∧
        Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0))) ∧
    (P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))} = 1 ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) ∧
    (TendstoInDistribution X atTop Z (fun _ => P) P ↔
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P))) := by
  refine ⟨prob_real_iff P X Z, fun p hp => ?_, source_almost_sure_convergence_iff P X Z hX hZ,
    (source_law_convergence_definition P P X Z (fun n => (hX n).aemeasurable)
      hZ.aemeasurable).1⟩
  unfold SourceDiagramMeanConverges
  constructor
  · rintro ⟨hXm, hZm, h⟩
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    exact ⟨hXm, hZm, (source_mean_convergence_definition P X Z hp hXm hZm).1.mp h⟩
  · rintro ⟨hXm, hZm, h⟩
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    exact ⟨hXm, hZm, (source_mean_convergence_definition P X Z hp hXm hZm).1.mpr h⟩

/-- Solid arrow `Lᵖ ⇒ L¹` (lines 1106–1109), for every `p ≥ 1` (so for `p > 1`). -/
theorem source_diagram_Lp_to_L1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    {p : ℝ} (hp : 1 ≤ p) (h : SourceDiagramMeanConverges P X Z p) :
    SourceDiagramMeanConverges P X Z 1 := by
  obtain ⟨hXm, hZm, hc⟩ := h
  have hle : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp
  refine ⟨fun n => (hXm n).mono_exponent hle, hZm.mono_exponent hle, ?_⟩
  exact real_moment_order_tendsto_zero P (fun n ω => X n ω - Z ω) (fun n => (hX n).sub hZ)
    le_rfl hp hc

/-- Solid arrow `L¹ ⇒` probability (lines 1111–1113). -/
theorem source_diagram_L1_to_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (h : SourceDiagramMeanConverges P X Z 1) :
    SourceProbabilityConverges P X Z :=
  real_Lq_convergence_implies_probability P (fun n ω => X n ω - Z ω) (fun n => (hX n).sub hZ)
    le_rfl le_rfl h.2.2

/-- Solid arrow almost sure `⇒` probability (lines 1115–1117). -/
theorem source_diagram_ae_to_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    SourceProbabilityConverges P X Z :=
  almostSure_convergence_implies_probability P (fun n ω => X n ω - Z ω)
    (fun n => (hX n).sub hZ) (h.mono fun ω hω => by simpa using hω.sub_const (Z ω))

/-- Solid arrow probability `⇒` law (lines 1119–1121). -/
theorem source_diagram_probability_to_law (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (h : SourceProbabilityConverges P X Z) :
    TendstoInDistribution X atTop Z (fun _ => P) P :=
  sourceProbability_implies_tendstoInDistribution P X Z hX hZ h

/-- Dashed arrow probability `⇒` `L¹` under `(Xₙ)` u.i. (lines 1129–1132):
then all `Xₙ` and `Z` are integrable and `Xₙ → Z` in `L¹`. -/
theorem source_diagram_probability_UI_to_L1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (h : SourceProbabilityConverges P X Z) (hui : SourceUIDefinition P X) :
    SourceDiagramMeanConverges P X Z 1 := by
  have hu := (sourceUIDefinition_iff_uniformIntegrable P X hX).mp hui
  have hInt (n : ℕ) : Integrable (X n) P := memLp_one_iff_integrable.mp (hu.memLp n)
  have hu' := (sourceUIDefinition_iff_isUniformlyIntegrable P X).mp hui
  obtain ⟨hZi, hL⟩ := (cvdui_source_L1 P X hX Z hZ hInt).mpr ⟨(prob_real_iff P X Z).mp h, hu'⟩
  refine ⟨fun n => by simpa using (memLp_one_iff_integrable.mpr (hInt n)),
    by simpa using memLp_one_iff_integrable.mpr hZi, ?_⟩
  rw [mean_iff_eLpNorm P X Z hX hZ one_pos]
  simpa using hL

/-- The `Lᵖ` form of the dashed converse (theorem `cvdui`): convergence in
probability and `(|Xₙ|ᵖ)` u.i. give `Xₙ, Z ∈ Lᵖ` and `Xₙ → Z` in `Lᵖ`, `p ≥ 1`. -/
theorem source_diagram_probability_powUI_to_Lp (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    {p : ℝ} (hp : 1 ≤ p)
    (h : SourceProbabilityConverges P X Z)
    (hui : SourceUIDefinition P (fun n ω => |X n ω| ^ p)) :
    SourceDiagramMeanConverges P X Z p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hYm (n : ℕ) : Measurable (fun ω => |X n ω| ^ p) :=
    ((hX n).abs).pow_const p
  have hu := (sourceUIDefinition_iff_uniformIntegrable P _ hYm).mp hui
  have hMem (n : ℕ) : MemLp (X n) (ENNReal.ofReal p) P := by
    have hi : Integrable (fun ω => |X n ω| ^ p) P := memLp_one_iff_integrable.mp (hu.memLp n)
    refine (integrable_norm_rpow_iff (hX n).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp ?_
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using hi
  have hu' := (sourceUIDefinition_iff_isUniformlyIntegrable P _).mp hui
  simp only [nnnorm_abs_rpow] at hu'
  obtain ⟨hZm, hL⟩ := (cvdui_source_Lp_tails P X hX Z hZ p hp hMem).mpr
    ⟨(prob_real_iff P X Z).mp h, hu'⟩
  exact ⟨hMem, hZm, (mean_iff_eLpNorm P X Z hX hZ hp0).mpr hL⟩

/-- Dashed arrow `L¹ ⇒ Lᵖ` under `(|Xₙ|ᵖ)` u.i. (lines 1123–1127), `p > 1`:
`L¹` convergence (hence convergence in probability) together with `(|Xₙ|ᵖ)` u.i.
gives `Xₙ, Z ∈ Lᵖ` and `Xₙ → Z` in `Lᵖ`. -/
theorem source_diagram_L1_powUI_to_Lp (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    {p : ℝ} (hp : 1 < p)
    (h : SourceDiagramMeanConverges P X Z 1)
    (hui : SourceUIDefinition P (fun n ω => |X n ω| ^ p)) :
    SourceDiagramMeanConverges P X Z p :=
  source_diagram_probability_powUI_to_Lp P X Z hX hZ hp.le
    (source_diagram_L1_to_probability P X Z hX hZ h) hui

/-- Dashed arrow probability `⇒` almost sure along a subsequence (lines 1134–1137). -/
theorem source_diagram_probability_subsequence_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (h : SourceProbabilityConverges P X Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => X (φ k) ω) atTop (𝓝 (Z ω)) :=
  exists_strictMono_subsequence_tendsto_ae_of_tendsto_probability P X Z
    ((prob_real_iff P X Z).mp h)

/-- Dashed arrow law `⇒` probability for a constant limit (lines 1139–1144):
if `Z = c` almost surely, convergence in law gives convergence in probability. -/
theorem source_diagram_law_constant_to_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Measurable (X n)) {c : ℝ}
    (hc : Z =ᵐ[P] fun _ => c)
    (h : TendstoInDistribution X atTop Z (fun _ => P) P) :
    SourceProbabilityConverges P X Z :=
  source_weak_to_probability_at_ae_constant P X Z hX hc h

end ProSto.Basics
