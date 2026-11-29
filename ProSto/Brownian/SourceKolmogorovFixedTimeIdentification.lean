import ProSto.Brownian.SourceKolmogorovOriginalExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The fixed-time Lᵖ error, Markov/Borel–Cantelli subsequence and
identification of the actual dyadic extension on the original space. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace ProSto.Brownian

/-- The source hypothesis controls the pth moment of the error, whether or
not the original observations have finite pth moments separately. -/
theorem kolmogorov_increment_moment_convergence {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε c : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => ∫ ω, ‖X (u n) ω-X t ω‖^p ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω, ‖X (u n) ω-X t ω‖^p ∂P)^(p⁻¹:ℝ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => |(u n:ℝ)-(t:ℝ)|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((NNReal.tendsto_coe.mpr hu).sub (tendsto_const_nhds (x := (t:ℝ)))).abs
  have he : 0 < 1+ε := by linarith
  have hmax : Tendsto (fun n => c*|(u n:ℝ)-(t:ℝ)|^(1+ε)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow he.ne',mul_zero,Function.comp_def] using
      (((Real.continuous_rpow_const he.le).tendsto 0).comp hd).const_mul c
  have hm := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
    (fun n => integral_nonneg (fun ω => Real.rpow_nonneg (norm_nonneg (X (u n) ω-X t ω)) p))
    (fun n => (hM (u n) t).2)
  refine ⟨hm,?_⟩
  simpa only [Real.zero_rpow (inv_ne_zero hp.ne'), Function.comp_def] using
    ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).tendsto 0).comp hm

private theorem seminorm_from_root_error {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (P : Measure Ω) (D : ℕ → Ω → F) (p : ℝ≥0) (hp : 0 < p)
    (hm : ∀ n, AEStronglyMeasurable (D n) P)
    (hi : ∀ n, Integrable (fun ω => ‖D n ω‖^(p:ℝ)) P)
    (ht : Tendsto (fun n => (∫ ω, ‖D n ω‖^(p:ℝ) ∂P)^((p:ℝ)⁻¹)) atTop (𝓝 0)) :
    (∀ n, MemLp (D n) (p:ℝ≥0∞) P) ∧ Tendsto (fun n => eLpNorm (D n) (p:ℝ≥0∞) P) atTop (𝓝 0) := by
  have hp' : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hLp (n) : MemLp (D n) (p:ℝ≥0∞) P :=
    (integrable_norm_rpow_iff (hm n) hp' ENNReal.coe_ne_top).mp (by simpa using hi n)
  refine ⟨hLp,?_⟩
  have he (n) : eLpNorm (D n) (p:ℝ≥0∞) P = ENNReal.ofReal ((∫ ω, ‖D n ω‖^(p:ℝ) ∂P)^((p:ℝ)⁻¹)) := by
    rw [← ofReal_lpNorm (hLp n),lpNorm_nnreal_eq_integral_norm_rpow hp.ne' (hm n)]
  simp only [he]
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp ht

/-- The scalar error has eLpNorm tending to zero under the moment bound alone.
The Banach-valued difference has exactly the same conclusion under the
strong measurability required by Mathlib's Bochner-space eLpNorm. Neither
conclusion needs any individual observation to have a finite pth moment. -/
theorem kolmogorov_difference_eLpNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p : ℝ≥0) (hp : 0 < p) (ε c : ℝ) (hε : 0 < ε)
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^(p:ℝ)) P ∧
      (∫ ω, ‖X s ω-X t ω‖^(p:ℝ) ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    let D := fun n ω => X (u n) ω-X t ω
    (∀ n, MemLp (fun ω => ‖D n ω‖) (p:ℝ≥0∞) P) ∧
      Tendsto (fun n => eLpNorm (fun ω => ‖D n ω‖) (p:ℝ≥0∞) P) atTop (𝓝 0) ∧
      ((∀ n, AEStronglyMeasurable (D n) P) → (∀ n, MemLp (D n) (p:ℝ≥0∞) P) ∧
        Tendsto (fun n => eLpNorm (D n) (p:ℝ≥0∞) P) atTop (𝓝 0)) := by
  let D := fun n ω => X (u n) ω - X t ω
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hroot := (kolmogorov_increment_moment_convergence P X p ε c hpr hε hM u t hu).2
  have hi (n) := (hM (u n) t).1
  have hm (n) : AEStronglyMeasurable (fun ω => ‖D n ω‖) P := by
    have H := (Real.continuous_rpow_const (inv_nonneg.mpr hpr.le)).measurable.comp_aemeasurable
      (hi n).aestronglyMeasurable.aemeasurable
    simpa only [D,Function.comp_def,← Real.rpow_mul (norm_nonneg _),mul_inv_cancel₀ hpr.ne',
      Real.rpow_one] using H.aestronglyMeasurable
  have hs := seminorm_from_root_error P (fun n ω => ‖D n ω‖) p hp hm
    (fun n => by simpa only [Real.norm_eq_abs, abs_norm,D] using hi n)
    (by simpa only [Real.norm_eq_abs, abs_norm,D] using hroot)
  exact ⟨hs.1,hs.2,fun h => seminorm_from_root_error P D p hp h hi hroot⟩

/-- For measurable observations in a separable Banach target the vector
difference seminorm assertion uses only the original increment hypothesis. -/
theorem kolmogorov_separable_difference_eLpNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable (X t))
    (p : ℝ≥0) (hp : 0 < p) (ε c : ℝ) (hε : 0 < ε)
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^(p:ℝ)) P ∧
      (∫ ω, ‖X s ω-X t ω‖^(p:ℝ) ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    (∀ n, MemLp (X (u n)-X t) (p:ℝ≥0∞) P) ∧
      Tendsto (fun n => eLpNorm (X (u n)-X t) (p:ℝ≥0∞) P) atTop (𝓝 0) :=
  (kolmogorov_difference_eLpNorm P X p hp ε c hε hM u t hu).2.2
    (fun n => ((hX (u n)).sub (hX t)).aestronglyMeasurable)

/-- For observations that are members of Bochner Lᵖ, the original Lᵖ
classes themselves converge. -/
theorem kolmogorov_observation_Lp_convergence {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p : ℝ≥0) (hp : 1 ≤ p)
    (ε c : ℝ) (hε : 0 < ε)
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^(p:ℝ)) P ∧
      (∫ ω, ‖X s ω-X t ω‖^(p:ℝ) ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t))
    (huLp : ∀ n, MemLp (X (u n)) (p:ℝ≥0∞) P) (htLp : MemLp (X t) (p:ℝ≥0∞) P) :
    let : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
    Tendsto (fun n => (huLp n).toLp (X (u n))) atTop (𝓝 (htLp.toLp (X t))) := by
  let : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hp' : (0:ℝ≥0)<p := zero_lt_one.trans_le hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (kolmogorov_increment_moment_convergence P X (p:ℝ) ε c (by exact_mod_cast hp') hε hM u t hu).2
  convert h using 1
  ext n
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm, lpNorm_nnreal_eq_integral_norm_rpow hp'.ne'
    ((huLp n).sub htLp).aestronglyMeasurable]
  rfl

/-- A single inverse-uniform observation repeated at every time satisfies the
increment criterion, yet no individual section is in L¹. -/
theorem kolmogorov_uncontrolled_initial_moment :
    let P := (volume : Measure ℝ).restrict (Ioo 0 1)
    let X := fun (_ : ℝ≥0) (ω : ℝ) => ω ^ (-1:ℝ)
    IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
      (∀ s t, Integrable (fun ω => ‖X s ω-X t ω‖^(1:ℝ)) P ∧
        (∫ ω, ‖X s ω-X t ω‖^(1:ℝ) ∂P) ≤ |(s:ℝ)-(t:ℝ)|^(2:ℝ)) ∧
      ∀ t, ¬ MemLp (X t) 1 P := by
  dsimp only
  refine ⟨⟨by simp [Real.volume_Ioo]⟩,fun _ => by fun_prop,fun s t => ?_,fun t h => ?_⟩
  · simp only [sub_self,norm_zero,Real.rpow_one,integral_zero]
    exact ⟨integrable_const _, Real.rpow_nonneg (abs_nonneg _) _⟩
  · have hh : IntegrableOn (fun x : ℝ => x^(-1:ℝ)) (Ioo 0 1) := memLp_one_iff_integrable.mp h
    exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hh)

/-- Extract a bona fide strictly increasing subsequence of the originals
using Markov's inequality and the Borel–Cantelli extraction in measure. -/
theorem kolmogorov_original_subsequence {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε c : ℝ) (hp : 0 < p) (hε : 0 < ε) (hc : 0 ≤ c)
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε))
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure P (fun n => X (u n)) atTop (X t) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n => X (u (φ n)) ω) atTop (𝓝 (X t ω)) := by
  have hpow (s t : ℝ≥0) : (fun ω => edist (X s ω) (X t ω)^p) =
      (fun ω => ENNReal.ofReal (‖X s ω-X t ω‖^p)) := by
    funext ω
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hm (s t : ℝ≥0) : AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P := by
    rw [hpow]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hM s t).1.aestronglyMeasurable.aemeasurable
  have hm' := kolcon_time_sequence_in_measure P X p ε hp hε (ENNReal.ofReal c) ENNReal.ofReal_ne_top hm
    (fun s t => by
      rw [hpow, ← ofReal_integral_eq_lintegral_ofReal (hM s t).1 (.of_forall (fun _ => by positivity)),
        edist_dist, NNReal.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ 1+ε),
        ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hM s t).2) u t hu
  exact ⟨hm',hm'.exists_seq_tendsto_ae⟩

/-- At each time the constructed extension is almost surely the original
observation. At dyadic times they agree on the whole common event. The limit
comparison uses the original subsequence, the extension on that subsequence,
and the same-sample uniqueness of their limits. -/
theorem kolmogorov_source_fixed_time_identification {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E) (p ε c : ℝ)
    (hp : 0 < p) (hε : 0 < ε) (hc : 0 ≤ c) (hX : ∀ t, Measurable (X t))
    (hM : ∀ s t : ℝ≥0, Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s:ℝ)-(t:ℝ)|^(1+ε)) :
    ∃ (A : Set Ω) (Y : unitInterval → Ω → E), MeasurableSet A ∧ P A = 1 ∧
      (∀ ω ∈ A, ∀ s : KolmogorovDyadicDomain, Y s ω = X (kolconUnitTime s) ω) ∧
      (∀ ω ∉ A, ∀ t, Y t ω = 0) ∧ (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t, ∃ (u : ℕ → KolmogorovDyadicDomain) (φ : ℕ → ℕ),
        Tendsto (fun n => (u n).val) atTop (𝓝 t) ∧ StrictMono φ ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => X (kolconUnitTime (u (φ n))) ω) atTop (𝓝 (X (kolconUnitTime t) ω)) ∧
          Tendsto (fun n => Y (u (φ n)) ω) atTop (𝓝 (Y t ω)) ∧
          (∀ n, X (kolconUnitTime (u (φ n))) ω = Y (u (φ n)) ω)) ∧
      ∀ t, Y t =ᵐ[P] X (kolconUnitTime t) := by
  obtain ⟨A,Y,hA,hP,he,hz,hcY,_,hm,hd⟩ := kolmogorov_source_dyadic_extension P X p ε c hp hε hX hM
  have hAae := (mem_ae_iff_prob_eq_one hA).mpr hP
  have hseq (t : unitInterval) : ∃ (u : ℕ → KolmogorovDyadicDomain) (φ : ℕ → ℕ),
      Tendsto (fun n => (u n).val) atTop (𝓝 t) ∧ StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => X (kolconUnitTime (u (φ n))) ω) atTop (𝓝 (X (kolconUnitTime t) ω)) ∧
        Tendsto (fun n => Y (u (φ n)) ω) atTop (𝓝 (Y t ω)) ∧
        (∀ n, X (kolconUnitTime (u (φ n))) ω = Y (u (φ n)) ω) := by
    obtain ⟨u,hu,_⟩ := hd t
    have hu' : Tendsto (fun n => kolconUnitTime (u n)) atTop (𝓝 (kolconUnitTime t)) := by
      apply NNReal.tendsto_coe.mp
      exact (continuous_subtype_val.tendsto t).comp hu
    obtain ⟨φ,hφ,horig⟩ := (kolmogorov_original_subsequence P X p ε c hp hε hc hM _ _ hu').2
    refine ⟨u,φ,hu,hφ,?_⟩
    filter_upwards [hAae,horig] with ω hω hlim
    exact ⟨hlim,((hcY ω).tendsto t).comp (hu.comp hφ.tendsto_atTop),fun n => ((he ω hω).2.1 _).symm⟩
  refine ⟨A,Y,hA,hP,fun ω hω => (he ω hω).2.1,hz,hm,hcY,hseq,fun t => ?_⟩
  obtain ⟨u,φ,_,_,hφ⟩ := hseq t
  filter_upwards [hφ] with ω hω
  exact tendsto_nhds_unique hω.2.1 (hω.1.congr (fun n => hω.2.2 n))

end ProSto.Brownian
