import ProSto.Gaussian.SourceGaussianARExamWeakLimits
import ProSto.Martingales.L2BoundedSourceConvergence

/-! Failure of probability, almost-sure and L² convergence for the actual
autoregression, via the uniformly square-integrable iid innovations. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

/-- Convergence of the recursion in probability would force the shifted
innovations to converge in probability on the same space. -/
theorem gaussian_ar_exam_innovations_of_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (Z : Ω → ℝ)
    (h : TendstoInMeasure P (gaussianARFromInnovations θ ε) atTop Z) :
    TendstoInMeasure P (fun n => ε (n+1)) atTop (fun ω => (1-θ)*Z ω) := by
  let X := gaussianARFromInnovations θ ε
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm (n+1)).aestronglyMeasurable)).2
  intro s hs
  obtain ⟨v,hv,hvω⟩ := (h.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨u,hu,huω⟩ := (h.comp ((tendsto_add_atTop_nat 1).comp
    (hs.tendsto_atTop.comp hv.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨v ∘ u,hv.comp hu,?_⟩
  filter_upwards [hvω,huω] with ω h0 h1
  have hlim := h1.sub (tendsto_const_nhds.mul (h0.comp hu.tendsto_atTop) (a := θ))
  convert hlim using 1
  · funext n
    change ε ((s (v (u n)))+1) ω = θ * X (s (v (u n))) ω + ε ((s (v (u n)))+1) ω - θ * X (s (v (u n))) ω
    ring
  · congr 1
    ring

/-- The innovations have uniformly integrable squares, and distinct
innovations have squared L² distance exactly two. -/
theorem gaussian_ar_exam_innovation_L2_separation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let U := fun n => (show MemLp (ε n) 2 P from (hl n).memLp (memLp_id_gaussianReal 2)).toLp (ε n)
    UniformIntegrable ε 2 P ∧ UniformIntegrable (fun n ω => ε n ω ^ 2) 1 P ∧
      ∀ n m, n ≠ m → ‖U n - U m‖ ^ 2 = 2 := by
  intro U
  have h2 (k : ℕ) : MemLp (ε k) 2 P := (hl k).memLp (memLp_id_gaussianReal 2)
  have hui := MemLp.uniformIntegrable_of_identDistrib (by norm_num : (1:ℝ≥0∞)≤2) (by norm_num)
    (h2 0) (fun n => (hl n).identDistrib (hl 0))
  have hsq : MemLp (fun ω => ε 0 ω ^ 2) 1 P := memLp_one_iff_integrable.mpr (h2 0).integrable_sq
  have hsqUI := MemLp.uniformIntegrable_of_identDistrib (by norm_num : (1:ℝ≥0∞)≤1) (by norm_num)
    hsq (fun n => ((hl n).identDistrib (hl 0)).comp (by fun_prop : Measurable (fun x : ℝ => x^2)))
  refine ⟨hui,hsqUI,?_⟩
  intro n m hnm
  have hrep : (⇑(U n - U m)) =ᵐ[P] (ε n - ε m) :=
    (Lp.coeFn_sub _ _).trans ((h2 n).coeFn_toLp.sub (h2 m).coeFn_toLp)
  have hnorm := ProSto.Martingales.l2Source_norm_sq_eq_integral_sq (U n-U m)
  rw [hnorm]
  calc
    _ = ∫ ω, ε n ω * ε n ω - 2*(ε n ω*ε m ω) + ε m ω*ε m ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hrep] with ω h
      rw [h]
      change (ε n ω - ε m ω)^2 = _
      ring
    _ = 2 := by
      have hmul := (gaussian_ar_weighted_tail_energy P 0 ε hi hl).1
      have hmn := (h2 n).integrable_mul (h2 m)
      have hA := integral_add (((h2 n).integrable_mul (h2 n)).sub (hmn.const_mul 2)) ((h2 m).integrable_mul (h2 m))
      have hB := integral_sub ((h2 n).integrable_mul (h2 n)) (hmn.const_mul 2)
      simp only [Pi.sub_apply,Pi.mul_apply] at hA hB
      rw [hA,hB, integral_const_mul,hmul n n,hmul n m,hmul m m]
      norm_num [hnm]

/-- The square-UI Vitali argument on the original space. -/
theorem gaussian_ar_exam_innovation_probability_implies_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (Z : Ω → ℝ) (h : TendstoInMeasure P ε atTop Z) :
    MemLp Z 2 P ∧ Tendsto (fun n => eLpNorm (ε n - Z) 2 P) atTop (𝓝 0) := by
  have hui := (gaussian_ar_exam_innovation_L2_separation P ε hi hl).1
  have hz := hui.memLp_of_tendstoInMeasure h
  exact ⟨hz,(tendstoInMeasure_iff_tendsto_Lp_finite (by norm_num) (by norm_num)
    (fun n => (hl n).memLp (memLp_id_gaussianReal 2)) hz).mp ⟨h,hui.1⟩⟩

/-- For every θ the AR observations have no limit in probability, almost
surely, or in L². A probability limit would give an L²-Cauchy innovation
sequence, contrary to its exact squared separation. -/
theorem gaussian_ar_exam_no_probability_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    (¬ ∃ Z, TendstoInMeasure P X atTop Z) ∧
      (¬ ∃ Z : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) ∧
      (¬ ∃ Z : Ω → ℝ, Tendsto (fun n => eLpNorm (X n - Z) 2 P) atTop (𝓝 0)) := by
  intro X
  have hn : ¬ ∃ Z, TendstoInMeasure P X atTop Z := by
    rintro ⟨Z,h⟩
    let e (n : ℕ) := ε (n+1)
    let z := fun ω => (1-θ)*Z ω
    have he : TendstoInMeasure P e atTop z := gaussian_ar_exam_innovations_of_convergence P θ ε hm Z h
    have hei : iIndepFun e P := hi.precomp Nat.succ_injective
    have hel (k : ℕ) := hl (k+1)
    obtain ⟨hz,hL⟩ := gaussian_ar_exam_innovation_probability_implies_L2 P e hei hel z he
    let h2 : ∀ n, MemLp (e n) 2 P := fun n => (hel n).memLp (memLp_id_gaussianReal 2)
    let U := fun n => (h2 n).toLp (e n)
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' e h2 z hz).mpr hL
    have hzero : Tendsto (fun n => ‖U (n+1)-U n‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((ht.comp (tendsto_add_atTop_nat 1)).sub ht).norm.pow 2)
    have htwo (n : ℕ) : ‖U (n+1)-U n‖ ^ 2=2 :=
      (gaussian_ar_exam_innovation_L2_separation P e hei hel).2.2 _ _ (Nat.succ_ne_self _)
    simp only [htwo] at hzero
    have heq : (2:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds hzero
    norm_num at heq
  refine ⟨hn,?_,?_⟩
  · rintro ⟨Z,h⟩
    exact hn ⟨Z,tendstoInMeasure_of_tendsto_ae (fun n =>
      (gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2.aemeasurable.aestronglyMeasurable) h⟩
  · rintro ⟨Z,h⟩
    exact hn ⟨Z,tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h⟩

/-- Exact scalar law, weak convergence regimes and original-space
nonconvergence are distinct conclusions for this same process. -/
theorem gaussian_ar_exam_laws_and_no_probability_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P.map (X n), by
      rw [(gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2.map_eq]; infer_instance⟩
    (∀ n, HasLaw (X n) (gaussianReal 0 (gaussianARExamVariance θ n).toNNReal) P) ∧
      (|θ|<1 → Tendsto μ atTop (𝓝 (gaussianReal 0 (1/(1-θ^2):ℝ).toNNReal).toProbabilityMeasure)) ∧
      ((∃ ν : ProbabilityMeasure ℝ, Tendsto μ atTop (𝓝 ν)) ↔ |θ|<1) ∧
      ¬ ∃ Z, TendstoInMeasure P X atTop Z := by
  obtain ⟨hw,_,hr⟩ := gaussian_ar_exam_weak_law_classification P θ ε hm hi hl
  exact ⟨fun n => (gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2,hw,hr,
    (gaussian_ar_exam_no_probability_limit P θ ε hm hi hl).1⟩

end ProSto.Gaussian
