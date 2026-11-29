import ProSto.Brownian.ItoSourceCompactEvaluation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A raw adapted version of the actual compact L2 limit, on the same
original space and uncompleted filtration. A subsequence converges in the
continuous-path space; measurable pointwise limits give raw adaptation.
The continuous-path agreement is simultaneous in time on one full event. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def itoSourceCompactPoint (T t : ℝ≥0) : Icc (0 : ℝ≥0) T :=
  ⟨min t T,⟨bot_le,min_le_right _ _⟩⟩

lemma itoSourceCompactPoint_continuous (T : ℝ≥0) : Continuous (itoSourceCompactPoint T) :=
  (continuous_id.min continuous_const).subtype_mk _

/-- The actual dyadic compact limit has a same-space strongly adapted
version with AE continuous paths, all time marginals in L2, and one full
event of simultaneous agreement with the continuous compact limit. -/
theorem itoSource_compact_limit_adapted_continuous_version
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T) (X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P)
    (hX : Tendsto (fun n => (a n).compactLp hB j) atTop (𝓝 X)) :
    ∃ R : ℝ≥0 → Ω → ℝ, StronglyAdapted F R ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω=X ω (itoSourceCompactPoint T t)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => R t ω)) ∧
      (∀ t, MemLp (R t) 2 P) ∧ (∀ ω, R 0 ω=0) := by
  classical
  obtain ⟨σ,hσ,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  let R (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop (fun n =>
    (a (σ n)).process (B := B) j t ω)
  have hRaw : StronglyAdapted F R := fun t =>
    @StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _
      (fun n ω => (a (σ n)).process (B := B) j t ω) _ _
        (fun n => ((a (σ n)).process_martingale hB j).stronglyAdapted t)
  have hclass : ∀ᵐ ω ∂P, ∀ n : ℕ,
      (a n).compactLp hB j ω=(a n).compactPath hB j ω :=
    ae_all_iff.mpr (fun n => ((a n).compactPath_memLp hB j).coeFn_toLp)
  have hpath : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : Icc (0 : ℝ≥0) T,
      (a n).compactPath hB j ω t=(a n).process (B := B) j t ω :=
    ae_all_iff.mpr (fun n => (a n).compactPath_ae hB j)
  have hAgree : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω=X ω (itoSourceCompactPoint T t) := by
    filter_upwards [hseq,hclass,hpath] with ω hω hc hp
    intro t
    have ht := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hω
    have he : (fun n => (a (σ n)).compactLp hB j ω (itoSourceCompactPoint T t))=
        (fun n => (a (σ n)).process (B := B) j t ω) := by
      funext n
      rw [hc (σ n),hp (σ n) (itoSourceCompactPoint T t)]
      exact (congrFun ((a (σ n)).process_clamp j t) ω).symm
    change Tendsto (fun n => (a (σ n)).compactLp hB j ω (itoSourceCompactPoint T t))
      atTop (𝓝 (X ω (itoSourceCompactPoint T t))) at ht
    rw [he] at ht
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,ht⟩) ht
  refine ⟨R,hRaw,hAgree,?_,?_,?_⟩
  · filter_upwards [hAgree] with ω hω
    have he : (fun t => R t ω)=(fun t => X ω (itoSourceCompactPoint T t)) := funext hω
    rw [he]
    exact (X ω).continuous.comp (itoSourceCompactPoint_continuous T)
  · intro t
    have hh := (ContinuousMap.evalCLM ℝ (itoSourceCompactPoint T t) :
      C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).comp_memLp X
    apply MemLp.ae_eq (hf_Lp := hh)
    filter_upwards [hAgree] with ω hω
    exact (hω t).symm
  · intro ω
    change limUnder atTop (fun n => (a (σ n)).process (B := B) j 0 ω)=0
    have he : (fun n => (a (σ n)).process (B := B) j 0 ω)=(fun _ : ℕ => (0 : ℝ)) := by
      funext n
      exact itoSourceElementaryProcess_zero _ _ _ _ ω
    rw [he]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq

end
end ProSto.Brownian
