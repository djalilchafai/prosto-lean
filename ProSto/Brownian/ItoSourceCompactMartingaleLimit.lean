import ProSto.Brownian.ItoSourceAdaptedContinuousVersion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Original-filtration martingale identities for the compact completion.
Conditional expectation is the genuine L2 projection onto each original
past, with its AE relation to ordinary conditional expectation derived. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ)

def sourceItoConditionalL2 (t : ℝ≥0) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (F t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.le t))

lemma sourceItoConditionalL2_ae (t : ℝ≥0) (f : Lp ℝ 2 P) :
    (sourceItoConditionalL2 P F t f : Ω → ℝ) =ᵐ[P] P[f | F t] := by
  have he := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le t)
  change ((condExpL2 ℝ ℝ (F.le t) f : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] P[f | F t]
  simpa only [Lp.toLp_coeFn] using he

namespace ItoSourceDyadicElement
variable {P F} {T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoConditionalL2_process (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (s t : ℝ≥0) (hst : s≤t) :
    sourceItoConditionalL2 P F s (a.processLp hB j t)=a.processLp hB j s := by
  apply Lp.ext
  exact (sourceItoConditionalL2_ae P F s _).trans
    ((condExp_congr_ae (a.processLp_ae hB j t)).trans
      (((a.process_martingale hB j).2 s t hst).trans (a.processLp_ae hB j s).symm))

lemma processLp_clamp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    a.processLp hB j t=a.processLp hB j (min t T) := by
  apply Lp.ext
  filter_upwards [a.processLp_ae hB j t,a.processLp_ae hB j (min t T)] with ω ht hs
  rw [ht,hs]
  exact congrFun (a.process_clamp j t) ω

lemma compactLp_eval_any (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a : ItoSourceDyadicElement P F T) (t : ℝ≥0) :
    (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P (a.compactLp hB j)=a.processLp hB j t := by
  rw [a.compactLp_eval]
  exact (a.processLp_clamp hB j t).symm
end ItoSourceDyadicElement

/-- Internal compact-limit closure lemma: every strongly adapted version
of the actually constructed compact limit is a martingale for the original
filtration, without completing that filtration. Source inputs construct such
a version in the preceding module. -/
theorem itoSource_compact_limit_isMartingale
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T) (X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P)
    (hX : Tendsto (fun n => (a n).compactLp hB j) atTop (𝓝 X))
    (R : ℝ≥0 → Ω → ℝ) (hR : StronglyAdapted F R)
    (hAgree : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω=X ω (itoSourceCompactPoint T t)) :
    Martingale R F P := by
  let E (t : ℝ≥0) : Lp ℝ 2 P :=
    (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P X
  have ht (t : ℝ≥0) : Tendsto (fun n => (a n).processLp hB j t) atTop (𝓝 (E t)) := by
    have hh := ((ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).compLpL 2 P).continuous.tendsto X |>.comp hX
    simpa only [Function.comp_def,ItoSourceDyadicElement.compactLp_eval_any,E] using hh
  have hER (t : ℝ≥0) : (E t : Ω → ℝ) =ᵐ[P] R t := by
    have he := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).coeFn_compLpL X
    filter_upwards [he,hAgree] with ω he hω
    exact he.trans (hω t).symm
  refine ⟨hR,?_⟩
  intro s t hst
  have hce := (sourceItoConditionalL2 P F s).continuous.tendsto (E t) |>.comp (ht t)
  have hce' : Tendsto (fun n => (a n).processLp hB j s) atTop
      (𝓝 (sourceItoConditionalL2 P F s (E t))) := by
    simpa only [Function.comp_def,ItoSourceDyadicElement.sourceItoConditionalL2_process hB j _ s t hst] using hce
  have heq := tendsto_nhds_unique hce' (ht s)
  have hc := sourceItoConditionalL2_ae P F s (E t)
  rw [heq] at hc
  exact (condExp_congr_ae (hER t).symm).trans (hc.symm.trans (hER s))

end
end ProSto.Brownian
