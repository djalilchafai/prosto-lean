import ProSto.Gaussian.SourceGaussianARExamWeakLimits
import Mathlib.Topology.Sequences

/-! General weak convergence criterion for the one-dimensional Gaussian
laws in the AR exam solution, allowing zero variances and arbitrary means. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem gaussianWeakOfParameters
    (m : ℕ → ℝ) (v : ℕ → ℝ≥0) (a : ℝ) (b : ℝ≥0)
    (hm : Tendsto m atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => (gaussianReal (m n) (v n)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal a b).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [Measure.coe_toProbabilityMeasure,charFun_gaussianReal]
  have hm' := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hv' := Complex.continuous_ofReal.continuousAt.tendsto.comp (NNReal.tendsto_coe.mpr hv)
  exact (((hm'.const_mul (t:ℂ)).mul_const Complex.I).sub ((hv'.mul_const ((t:ℂ)^2)).div_const 2)).cexp

/-- Tightness bounds the means of symmetric Gaussian laws: a compact set
with mass above three quarters intersects its reflection about the mean. -/
private theorem gaussianWeakMeansBounded (m : ℕ → ℝ) (v : ℕ → ℝ≥0) (ν : ProbabilityMeasure ℝ)
    (h : Tendsto (fun n => (gaussianReal (m n) (v n)).toProbabilityMeasure) atTop (𝓝 ν)) :
    ∃ R : ℝ, ∀ n, m n ∈ Icc (-R) R := by
  let μ n := gaussianReal (m n) (v n)
  have hc : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun (ν:Measure ℝ) t)) := by
    intro t
    have h' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h t
    simp only [Measure.coe_toProbabilityMeasure] at h'
    exact h'
  have ht : IsTightMeasureSet (Set.range μ) := isTightMeasureSet_of_tendsto_charFun
    (by fun_prop : ContinuousAt (charFun (ν:Measure ℝ)) 0) hc
  obtain ⟨K,hK,hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (1/4) (by norm_num)
  obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R,fun n => ?_⟩
  let f := fun y : ℝ => 2*m n-y
  have hmap : (μ n).map f = μ n := by
    change (gaussianReal (m n) (v n)).map (2*m n-·) = _
    rw [gaussianReal_map_const_sub]
    change gaussianReal (2*m n-m n) (v n) = gaussianReal (m n) (v n)
    congr 1
    ring
  have hf : μ n (f ⁻¹' Kᶜ) ≤ 1/4 := by
    rw [← Measure.map_apply (by dsimp [f]; fun_prop) hK.isClosed.measurableSet.compl,hmap]
    exact hsmall _ ⟨n,rfl⟩
  have hex : ∃ y, y ∈ K ∧ f y ∈ K := by
    by_contra! hno
    have hu : Kᶜ ∪ f ⁻¹' Kᶜ = univ := by
      apply Set.eq_univ_of_forall
      intro y
      by_cases hy : y∈K
      · exact Or.inr (hno y hy)
      · exact Or.inl hy
    have hle := (measure_union_le (μ:=μ n) Kᶜ (f ⁻¹' Kᶜ)).trans (add_le_add (hsmall _ ⟨n,rfl⟩) hf)
    rw [hu,measure_univ] at hle
    have hr := ENNReal.toReal_mono (by norm_num : (1/4 + 1/4 : ℝ≥0∞) ≠ ∞) hle
    norm_num [ENNReal.toReal_add,ENNReal.toReal_div] at hr
  obtain ⟨y,hy,hy'⟩ := hex
  have h1 := hR y hy
  have h2 := hR (f y) hy'
  rw [Real.norm_eq_abs,abs_le] at h1 h2
  dsimp only [f] at h2
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- A sequence of real Gaussian laws has a weak limit exactly when its
means and variances have finite limits; the limiting law is Gaussian with
those parameters, including a Dirac mass when the limiting variance is zero. -/
theorem gaussian_ar_exam_general_weak_parameter_iff
    (m : ℕ → ℝ) (v : ℕ → ℝ≥0) (ν : ProbabilityMeasure ℝ) :
    Tendsto (fun n => (gaussianReal (m n) (v n)).toProbabilityMeasure) atTop (𝓝 ν) ↔
      ∃ a : ℝ, ∃ b : ℝ≥0, Tendsto m atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) ∧
        ν = (gaussianReal a b).toProbabilityMeasure := by
  constructor
  · intro h
    obtain ⟨t,ht,hpos⟩ := gvecProbability_nonzero_frequency (ν : Measure ℝ)
    have hcharacter := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h t).norm
    simp only [Measure.coe_toProbabilityMeasure] at hcharacter
    have he (n : ℕ) : ‖charFun (gaussianReal (m n) (v n)) t‖ =
        Real.exp (-(v n:ℝ)*(t^2/2)) := by
      rw [charFun_gaussianReal,Complex.norm_exp]
      congr 1
      simp [Complex.sub_re,Complex.mul_re,pow_two]
      ring
    let B := -(Real.log ‖charFun (ν:Measure ℝ) t‖)/(t^2/2)
    have hB : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 B) := by
      have hh := ((hcharacter.log hpos.ne').neg.div_const (t^2/2))
      apply hh.congr' (Eventually.of_forall fun n => ?_)
      change -(Real.log ‖charFun (gaussianReal (m n) (v n)) t‖)/(t^2/2) = _
      rw [he,Real.log_exp]
      field_simp [ht]
    have hB0 : 0≤B := ge_of_tendsto' hB (fun n => (v n).coe_nonneg)
    let b : ℝ≥0 := ⟨B,hB0⟩
    have hb : Tendsto v atTop (𝓝 b) := NNReal.tendsto_coe.mp hB
    obtain ⟨R,hR⟩ := gaussianWeakMeansBounded m v ν h
    have hfreq : ∃ᶠ n in atTop, m n ∈ Icc (-R) R := (Eventually.of_forall hR).frequently
    obtain ⟨a,_,s,hs,ha⟩ := isCompact_Icc.tendsto_subseq' hfreq
    have identify (x : ℝ) (q : ℕ → ℕ) (hq : StrictMono q) (hx : Tendsto (m ∘ q) atTop (𝓝 x)) :
        ν = (gaussianReal x b).toProbabilityMeasure :=
      tendsto_nhds_unique (h.comp hq.tendsto_atTop)
        (gaussianWeakOfParameters (m ∘ q) (v ∘ q) x b hx (hb.comp hq.tendsto_atTop))
    have haν := identify a s hs ha
    refine ⟨a,b,?_,hb,haν⟩
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hR)
    intro z _ hz
    obtain ⟨q,hq,hzq⟩ := hz.tendsto_subseq
    have eq := (identify z q hq hzq).symm.trans haν
    exact (gaussianReal_ext_iff.mp (Measure.toProbabilityMeasure_inj _ _ |>.mp eq)).1
  · rintro ⟨a,b,hm,hv,rfl⟩
    exact gaussianWeakOfParameters m v a b hm hv

/-- The pointwise limit of the exploding-variance characteristic
functions in the exam fails continuity at the origin. -/
theorem gaussian_ar_exam_indicator_zero_discontinuous :
    ¬ ContinuousAt (fun t : ℝ => if t=0 then (1:ℂ) else 0) 0 := by
  intro hc
  have hh := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero (n : ℕ) : 1 / ((n:ℝ)+1) ≠ 0 := by positivity
  have hbad : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,hzero,ite_false,ite_true] using hh
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hbad)

/-- The denominator restriction belongs to the quotient for the finite
variance, not to the general Gaussian weak convergence criterion. -/
theorem gaussian_ar_exam_weak_proof_quotient_counterexample :
    ¬ ∀ (θ : ℝ) (n : ℕ), gaussianARExamVariance θ n =
      (1-|θ|^(2*(n+1))) / (1-|θ|^2) := by
  intro h
  obtain ⟨h1,h0⟩ := gaussian_ar_exam_boundary_quotient_counterexample
  have he := h 1 0
  rw [h1,h0] at he
  norm_num at he

/-- Exact parameter and characteristic-function calculations for the original
AR observations, with separated formulas at both unit boundaries. -/
theorem gaussian_ar_exam_weak_proof_corrected
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k))
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    (∀ n, (∫ ω, X n ω ∂P)=0 ∧ Var[X n;P]=gaussianARExamVariance θ n) ∧
    (|θ| ≠ 1 → ∀ n, gaussianARExamVariance θ n =
      (1-|θ|^(2*(n+1))) / (1-|θ|^2)) ∧
    (|θ| = 1 → ∀ n, gaussianARExamVariance θ n = (n:ℝ)+1) ∧
    ((∃ L : ℝ, Tendsto (gaussianARExamVariance θ) atTop (𝓝 L)) ↔ |θ|<1) ∧
    (|θ|<1 → Tendsto (gaussianARExamVariance θ) atTop (𝓝 (1/(1-θ^2)))) ∧
    (1≤|θ| → ∀ t : ℝ, Tendsto (fun n => charFun (P.map (X n)) t) atTop
      (𝓝 (if t=0 then (1:ℂ) else 0))) := by
  obtain ⟨_,hq,hb,hs,hlg⟩ := gaussian_ar_exam_variance_regimes θ
  refine ⟨fun n => ?_,hq,hb,⟨?_,fun h => ⟨_,hs h⟩⟩,hs,
    (gaussian_ar_exam_weak_law_classification P θ ε hm hi hl).2.1⟩
  · obtain ⟨_,hm,hv,_⟩ := gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n
    exact ⟨hm,hv⟩
  · rintro ⟨L,hL⟩
    by_contra! h
    exact not_tendsto_nhds_of_tendsto_atTop (hlg h) L hL

end ProSto.Gaussian
