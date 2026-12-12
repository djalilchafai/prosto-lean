import ProSto.Basics.ConvergenceRelationsFull
import ProSto.Basics.SourceGaussianAndUniformConvergenceExamples

/-! # Convergence modes of `ch-rappels.tex`, lines 170–232

Convergence in probability (threshold `≥ ε`, equivalently `> ε`, equivalently
Mathlib's `TendstoInMeasure`), mean convergence of order `p ∈ [1,∞)` as the usual
convergence in `Lᵖ`, convergence in law by bounded continuous tests, the fact that
mean convergence of order `p` gives convergence of the moments up to order `p`
while almost sure, probability and law convergence do not, and the fact that
convergence in law only sees the marginal laws while the other modes see the coupling.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology NNReal
noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source definition of convergence in probability (`P(|Xₙ-X| ≥ ε) → 0` for
every `ε > 0`), in its real-valued and `ℝ≥0∞`-valued forms, is Mathlib's
convergence in measure. No measurability is needed. -/
theorem source_probability_convergence_definition (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    (SourceProbabilityConverges P X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - Z ω|}) atTop (𝓝 0)) ∧
    (SourceProbabilityConverges P X Z ↔ TendstoInMeasure P X atTop Z) := by
  have h1 : SourceProbabilityConverges P X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - Z ω|}) atTop (𝓝 0) := by
    refine forall₂_congr fun ε _ => ?_
    simpa only [measureReal_def, ENNReal.toReal_zero] using
      ENNReal.tendsto_toReal_iff (fi := atTop) (f := fun n => P {ω | ε ≤ |X n ω - Z ω|})
        (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top
  refine ⟨h1, h1.trans ?_⟩
  rw [tendstoInMeasure_iff_dist]
  simp only [Real.dist_eq]

/-- The non-strict threshold `≥ ε` of the source may be replaced by `> ε`. -/
theorem source_probability_convergence_strict_threshold (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    SourceProbabilityConverges P X Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | ε < |X n ω - Z ω|}) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (h ε hε)
    exact measureReal_mono (fun ω (hω : ε < _) => le_of_lt hω)
  · intro h ε hε
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (h (ε/2) (half_pos hε))
    exact measureReal_mono (fun ω (hω : ε ≤ _) => show ε/2 < |X n ω - Z ω| by linarith)

/-- Convergence in law (Mathlib's weak convergence of the laws, as probability
measures) is the convergence `E f(Xₙ) → E f(X)` for every continuous bounded
`f : ℝ → ℝ`, equivalently `∫ f dμₙ → ∫ f dμ` for the laws `μₙ`, `μ`. -/
theorem source_law_convergence_definition {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z Q) :
    (TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂Q))) ∧
    (TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun n => ∫ x, f x ∂(P.map (X n))) atTop (𝓝 (∫ x, f x ∂(Q.map Z)))) := by
  have hmap (f : ℝ → ℝ) (hf : Continuous f) :
      (fun n => ∫ x, f x ∂(P.map (X n))) = (fun n => ∫ ω, f (X n ω) ∂P) ∧
      ∫ x, f x ∂(Q.map Z) = ∫ ω, f (Z ω) ∂Q :=
    ⟨funext fun n => integral_map (hX n) hf.aestronglyMeasurable,
      integral_map hZ hf.aestronglyMeasurable⟩
  have h1 : TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ]
    constructor
    · rintro h f hf ⟨C, hC⟩
      exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hf C
        (fun x => by simpa only [Real.norm_eq_abs] using hC x))
    · intro h F
      exact h F F.continuous ⟨‖F‖, fun x => by
        simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x⟩
  refine ⟨h1, h1.trans ?_⟩
  refine forall₂_congr fun f hf => imp_congr_right fun _ => ?_
  rw [(hmap f hf).1, (hmap f hf).2]

/-- Convergence in law depends only on the marginal laws of `Xₙ` and `X`; the
variables may even live on different probability spaces. -/
theorem source_law_convergence_depends_only_on_marginals
    {Ω' Θ Θ' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Θ] [MeasurableSpace Θ']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (P' : Measure Θ) [IsProbabilityMeasure P'] (Q' : Measure Θ') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (X' : ℕ → Θ → ℝ) (Z' : Θ' → ℝ)
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z Q)
    (hX' : ∀ n, AEMeasurable (X' n) P') (hZ' : AEMeasurable Z' Q')
    (hlaw : ∀ n, P.map (X n) = P'.map (X' n)) (hlim : Q.map Z = Q'.map Z') :
    TendstoInDistribution X atTop Z (fun _ => P) Q ↔
      TendstoInDistribution X' atTop Z' (fun _ => P') Q' := by
  rw [(source_law_convergence_definition P Q X Z hX hZ).2,
    (source_law_convergence_definition P' Q' X' Z' hX' hZ').2]
  simp only [hlaw, hlim]

/-- On the standard Gaussian space, the constant sequence `G` and the two limits
`G`, `-G` have identical marginal laws; law convergence holds for both couplings,
whereas almost sure, probability and every mean order convergence hold for the
first coupling and fail for the second. -/
theorem source_coupling_seen_by_other_modes :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (G : ℝ → ℝ), Measurable G ∧
      P.map G = P.map (-G) ∧
      TendstoInDistribution (fun _ : ℕ => G) atTop G (fun _ => P) P ∧
      TendstoInDistribution (fun _ : ℕ => G) atTop (-G) (fun _ => P) P ∧
      (∀ᵐ ω ∂P, Tendsto (fun _ : ℕ => G ω) atTop (𝓝 (G ω))) ∧
      SourceProbabilityConverges P (fun _ => G) G ∧
      (∀ p : ℝ, 1 ≤ p → SourceMeanOrderConverges P (fun _ => G) G p) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun _ : ℕ => G ω) atTop (𝓝 ((-G) ω))) ∧
      ¬ SourceProbabilityConverges P (fun _ => G) (-G) ∧
      (∀ p : ℝ, 1 ≤ p → ¬ SourceMeanOrderConverges P (fun _ => G) (-G) p) := by
  let P : Measure ℝ := gaussianReal 0 1
  have hG : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) P := HasLaw.id
  have hm : Measurable (id : ℝ → ℝ) := measurable_id
  have hmn : Measurable (-(id : ℝ → ℝ)) := measurable_id.neg
  obtain ⟨hw, -, hnot⟩ := source_standard_gaussian_sign_reversal P id hG
  have hneg : HasLaw (-(id : ℝ → ℝ)) (gaussianReal 0 1) P := by
    simpa using gaussianReal_neg hG
  have hrel (Y : ℝ → ℝ) (hY : Measurable Y) :=
    convergence_relations_independent P (fun _ : ℕ => (id : ℝ → ℝ)) Y (fun _ => hm) hY
      (p := 1) (q := 1) le_rfl le_rfl
  have hmean (p : ℝ) (hp : 1 ≤ p) : SourceMeanOrderConverges P (fun _ => id) id p := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    simp [SourceMeanOrderConverges, ENNReal.zero_rpow_of_pos hp0, hp0]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun _ : ℕ => (id : ℝ → ℝ) ω) atTop (𝓝 (id ω)) :=
    ae_of_all _ fun _ => tendsto_const_nhds
  refine ⟨P, inferInstance, id, hm, ?_, tendstoInDistribution_const hm.aemeasurable, hw, hae,
    (hrel id hm).2.2.1 hae, hmean, fun h => hnot ((hrel _ hmn).2.2.1 h), hnot, ?_⟩
  · rw [hG.map_eq, hneg.map_eq]
  · intro p hp h
    exact hnot ((convergence_relations_independent P (fun _ : ℕ => (id : ℝ → ℝ)) (-id)
      (fun _ => hm) hmn hp le_rfl).2.1 h)

private lemma eLpNorm_ofReal_eq_lintegral (P : Measure Ω) (f : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f P) :
    eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂P) ^ (1 / p) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp [eLpNorm', eNorm_eq_nnNorm]

private lemma integral_abs_rpow_eq_toReal (P : Measure Ω) (f : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    ∫ ω, |f ω| ^ p ∂P = (∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂P).toReal ∧
      ∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂P ≠ ∞ := by
  constructor
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
      (by simpa only [Real.norm_eq_abs] using
        (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs,
      eNorm_eq_nnNorm]
  · have h := hf.eLpNorm_lt_top
    rw [eLpNorm_ofReal_eq_lintegral P f hp hf.aestronglyMeasurable] at h
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at h
    exact lt_irrefl _ h

private lemma tendsto_rpow_zero_iff {L : ℕ → ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => L n ^ (1 / p)) atTop (𝓝 0) ↔ Tendsto L atTop (𝓝 0) := by
  constructor
  · intro h
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h
    simp only [ENNReal.zero_rpow_of_pos hp, Function.comp_def] at h2
    refine h2.congr fun n => ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · intro h
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), Function.comp_def] using h2

/-- The source's mean order `p` convergence, for `p ∈ [1,∞)` and actual `Lᵖ`
variables, is the usual convergence in the Banach space `Lᵖ`, and also the
convergence `E(|Xₙ-X|^p) → 0` written with the real Bochner expectation. -/
theorem source_mean_convergence_definition (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hZ : MemLp Z (ENNReal.ofReal p) P) :
    (SourceMeanOrderConverges P X Z p ↔
      Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) ∧
    (Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 (hZ.toLp Z)) ↔
      Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hD (n : ℕ) : MemLp (fun ω => X n ω - Z ω) (ENNReal.ofReal p) P := (hX n).sub hZ
  have key : SourceMeanOrderConverges P X Z p ↔
      Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0) := by
    unfold SourceMeanOrderConverges
    rw [tendsto_rpow_zero_iff hp0]
    have he (n : ℕ) := integral_abs_rpow_eq_toReal P _ hp0 (hD n)
    simp only [fun n => (he n).1]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal_iff (fun n => (he n).2) ENNReal.zero_ne_top).symm
  refine ⟨key, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX Z hZ, ← key]
  unfold SourceMeanOrderConverges
  simp only [fun n => eLpNorm_ofReal_eq_lintegral P _ hp0 ((hX n).aestronglyMeasurable.sub hZ.aestronglyMeasurable)]
  rfl

private lemma ennreal_tendsto_of_two_sided {u e : ℕ → ℝ≥0∞} {v : ℝ≥0∞} (hv : v ≠ ∞)
    (h1 : ∀ n, u n ≤ v + e n) (h2 : ∀ n, v ≤ u n + e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  rw [ENNReal.tendsto_nhds hv]
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds ENNReal.zero_ne_top).mp he ε hε] with n hn
  have hn' : e n ≤ ε := by simpa using hn.2
  exact ⟨tsub_le_iff_right.mpr ((h2 n).trans (by gcongr)), (h1 n).trans (by gcongr)⟩

private lemma eLpNorm_error_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hZ : MemLp Z (ENNReal.ofReal p) P)
    (h : Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) {q : ℝ} (hqp : q ≤ p) :
    Tendsto (fun n => eLpNorm (X n - Z) (ENNReal.ofReal q) P) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hs := (source_mean_convergence_definition P X Z hp hX hZ).1.mpr h
  unfold SourceMeanOrderConverges at hs
  have hp' : Tendsto (fun n => eLpNorm (X n - Z) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
    refine hs.congr fun n => ?_
    rw [eLpNorm_ofReal_eq_lintegral P _ hp0
      ((hX n).aestronglyMeasurable.sub hZ.aestronglyMeasurable)]
    rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp' (fun _ => zero_le)
    (fun n => eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp))

/-- Mean convergence of order `p ≥ 1` gives convergence of every absolute moment
of order `q ∈ (0,p]`, for the actual Bochner expectations. -/
theorem source_mean_convergence_absolute_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hZ : MemLp Z (ENNReal.ofReal p) P)
    (h : Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) {q : ℝ} (hq : 0 < q)
    (hqp : q ≤ p) :
    Tendsto (fun n => ∫ ω, |X n ω| ^ q ∂P) atTop (𝓝 (∫ ω, |Z ω| ^ q ∂P)) := by
  have hXq (n : ℕ) : MemLp (X n) (ENNReal.ofReal q) P :=
    (hX n).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hZq : MemLp Z (ENNReal.ofReal q) P := hZ.mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hd := eLpNorm_error_tendsto P X Z hp hX hZ h hqp
  have hB := (integral_abs_rpow_eq_toReal P Z hq hZq).2
  have hpow (f : Ω → ℝ) (hf : AEStronglyMeasurable f P) :
      eLpNorm f (ENNReal.ofReal q) P ^ q = ∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ q ∂P := by
    rw [eLpNorm_ofReal_eq_lintegral P f hq hf, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one]
  have hA : Tendsto (fun n => ∫⁻ ω, (‖X n ω‖₊ : ℝ≥0∞) ^ q ∂P) atTop
      (𝓝 (∫⁻ ω, (‖Z ω‖₊ : ℝ≥0∞) ^ q ∂P)) := by
    rcases le_or_gt 1 q with h1 | h1
    · have h1' : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr h1
      have hnorm : Tendsto (fun n => eLpNorm (X n) (ENNReal.ofReal q) P) atTop
          (𝓝 (eLpNorm Z (ENNReal.ofReal q) P)) := by
        refine ennreal_tendsto_of_two_sided hZq.eLpNorm_lt_top.ne (fun n => ?_) (fun n => ?_) hd
        · calc eLpNorm (X n) (ENNReal.ofReal q) P
              = eLpNorm (Z + (X n - Z)) (ENNReal.ofReal q) P := by congr 1; abel
            _ ≤ _ := eLpNorm_add_le h1'
        · calc eLpNorm Z (ENNReal.ofReal q) P
              = eLpNorm (X n - (X n - Z)) (ENNReal.ofReal q) P := by congr 1; abel
            _ ≤ _ := eLpNorm_sub_le h1'
      have h2 := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp hnorm
      simpa only [Function.comp_def, hpow _ (hXq _).aestronglyMeasurable,
        hpow _ hZq.aestronglyMeasurable] using h2
    · have he : Tendsto (fun n => ∫⁻ ω, (‖X n ω - Z ω‖₊ : ℝ≥0∞) ^ q ∂P) atTop (𝓝 0) := by
        have h2 := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp hd
        rw [ENNReal.zero_rpow_of_pos hq] at h2
        refine h2.congr fun n => ?_
        rw [Function.comp_apply,
          hpow _ ((hXq n).aestronglyMeasurable.sub hZq.aestronglyMeasurable)]
        rfl
      have hpt (x z : ℝ) :
          (‖x‖₊ : ℝ≥0∞) ^ q ≤ (‖z‖₊ : ℝ≥0∞) ^ q + (‖x - z‖₊ : ℝ≥0∞) ^ q := by
        have htri : (‖x‖₊ : ℝ≥0∞) ≤ (‖z‖₊ : ℝ≥0∞) + ‖x - z‖₊ := by
          have : ‖x‖₊ ≤ ‖z‖₊ + ‖x - z‖₊ := by
            simpa using nnNorm_add_le z (x - z)
          exact_mod_cast this
        calc (‖x‖₊ : ℝ≥0∞) ^ q ≤ ((‖z‖₊ : ℝ≥0∞) + ‖x - z‖₊) ^ q :=
              ENNReal.rpow_le_rpow htri hq.le
          _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ hq.le h1.le
      have hmZ : AEMeasurable (fun ω => (‖Z ω‖₊ : ℝ≥0∞) ^ q) P := by
        have := hZq.aestronglyMeasurable.aemeasurable
        fun_prop
      have hmX (n : ℕ) : AEMeasurable (fun ω => (‖X n ω‖₊ : ℝ≥0∞) ^ q) P := by
        have := (hXq n).aestronglyMeasurable.aemeasurable
        fun_prop
      refine ennreal_tendsto_of_two_sided hB (fun n => ?_) (fun n => ?_) he
      · calc ∫⁻ ω, (‖X n ω‖₊ : ℝ≥0∞) ^ q ∂P
            ≤ ∫⁻ ω, (‖Z ω‖₊ : ℝ≥0∞) ^ q + (‖X n ω - Z ω‖₊ : ℝ≥0∞) ^ q ∂P :=
              lintegral_mono fun ω => hpt _ _
          _ = _ := lintegral_add_left' hmZ _
      · calc ∫⁻ ω, (‖Z ω‖₊ : ℝ≥0∞) ^ q ∂P
            ≤ ∫⁻ ω, (‖X n ω‖₊ : ℝ≥0∞) ^ q + (‖X n ω - Z ω‖₊ : ℝ≥0∞) ^ q ∂P :=
              lintegral_mono fun ω => by
                have h := hpt (Z ω) (X n ω)
                rwa [← nnNorm_neg (Z ω - X n ω), neg_sub] at h
          _ = _ := lintegral_add_left' (hmX n) _
  have hfin := (ENNReal.tendsto_toReal hB).comp hA
  simpa only [Function.comp_def, ← (integral_abs_rpow_eq_toReal P _ hq (hXq _)).1,
    ← (integral_abs_rpow_eq_toReal P Z hq hZq).1] using hfin

private lemma integrable_abs_rpow_of_memLp (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω => |f ω| ^ p) P := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using hf.integrable_norm_rpow'

/-- Mean convergence of order `p ≥ 1` gives convergence of the signed moments
`E(Xₙ^k)` for every integer order `k ≤ p`. -/
theorem source_mean_convergence_integer_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hZ : MemLp Z (ENNReal.ofReal p) P)
    (h : Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) {k : ℕ} (hk : (k : ℝ) ≤ p) :
    Tendsto (fun n => ∫ ω, X n ω ^ k ∂P) atTop (𝓝 (∫ ω, Z ω ^ k ∂P)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hkq : (0 : ℝ) < k := by exact_mod_cast hk0
  have he (y : ℝ) : |max y 0| ^ (k : ℝ) = (max y 0) ^ k := by
    rw [abs_of_nonneg (le_max_right _ _), Real.rpow_natCast]
  have hint (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal p) P) :
      Integrable (fun ω => (max (f ω) 0) ^ k) P := by
    have := integrable_abs_rpow_of_memLp P _ hkq.le
      (hf.pos_part.mono_exponent (ENNReal.ofReal_le_ofReal hk))
    simpa only [he] using this
  have part (Y : ℕ → Ω → ℝ) (W : Ω → ℝ) (hY : ∀ n, MemLp (Y n) (ENNReal.ofReal p) P)
      (hW : MemLp W (ENNReal.ofReal p) P)
      (hYW : Tendsto (fun n => ∫ ω, |Y n ω - W ω| ^ p ∂P) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ ω, (max (Y n ω) 0) ^ k ∂P) atTop
        (𝓝 (∫ ω, (max (W ω) 0) ^ k ∂P)) := by
    have hpos := source_mean_convergence_absolute_moments P (fun n ω => max (Y n ω) 0)
      (fun ω => max (W ω) 0) hp (fun n => (hY n).pos_part) hW.pos_part ?_ hkq hk
    · simpa only [he] using hpos
    · refine squeeze_zero (fun n => integral_nonneg fun ω => by positivity)
        (fun n => integral_mono ?_ ?_ ?_) hYW
      · exact integrable_abs_rpow_of_memLp P _ hp0.le ((hY n).pos_part.sub hW.pos_part)
      · exact integrable_abs_rpow_of_memLp P _ hp0.le ((hY n).sub hW)
      · intro ω
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) hp0.le
  have hneg : Tendsto (fun n => ∫ ω, |(-X n ω) - (-Z ω)| ^ p ∂P) atTop (𝓝 0) := by
    refine h.congr fun n => ?_
    congr 1
    funext ω
    rw [neg_sub_neg, abs_sub_comm]
  have hdec (x : ℝ) : x ^ k = (max x 0) ^ k + (-1) ^ k * (max (-x) 0) ^ k := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero_pow hk0.ne', mul_zero, add_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_pow hk0.ne', zero_add,
        ← mul_pow]
      simp
  have hsplit (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal p) P) :
      ∫ ω, f ω ^ k ∂P =
        ∫ ω, (max (f ω) 0) ^ k ∂P + (-1) ^ k * ∫ ω, (max (-f ω) 0) ^ k ∂P := by
    simp_rw [hdec (f _)]
    have h2 : Integrable (fun ω => (-1 : ℝ) ^ k * (max (-f ω) 0) ^ k) P :=
      (hint (fun ω => -f ω) hf.neg).const_mul _
    rw [integral_add (hint f hf) h2, integral_const_mul]
  have hlim := (part X Z hX hZ h).add
    ((part (fun n ω => -X n ω) (fun ω => -Z ω) (fun n => (hX n).neg) hZ.neg hneg).const_mul
      ((-1 : ℝ) ^ k))
  rw [hsplit Z hZ]
  exact hlim.congr fun n => (hsplit (X n) (hX n)).symm

/-- The two conclusions of the moment statement: for `p ∈ [1,∞)`, actual `Lᵖ`
variables with `E(|Xₙ-X|^p) → 0` have convergent absolute moments of every order
`q ∈ (0,p]` and convergent signed moments of every integer order `k ≤ p`. -/
theorem source_mean_convergence_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) P) (hZ : MemLp Z (ENNReal.ofReal p) P)
    (h : Tendsto (fun n => ∫ ω, |X n ω - Z ω| ^ p ∂P) atTop (𝓝 0)) :
    (∀ q : ℝ, 0 < q → q ≤ p →
      Tendsto (fun n => ∫ ω, |X n ω| ^ q ∂P) atTop (𝓝 (∫ ω, |Z ω| ^ q ∂P))) ∧
    (∀ k : ℕ, (k : ℝ) ≤ p →
      Tendsto (fun n => ∫ ω, X n ω ^ k ∂P) atTop (𝓝 (∫ ω, Z ω ^ k ∂P))) :=
  ⟨fun _ hq hqp => source_mean_convergence_absolute_moments P X Z hp hX hZ h hq hqp,
    fun _ hk => source_mean_convergence_integer_moments P X Z hp hX hZ h hk⟩

/-- The uniform shrinking spikes `(n+1) 1_{U ≤ 1/(n+1)}`, on the uniform law of
`[0,1]`, converge to zero almost surely, in probability and in law, and lie in
every `Lᵖ`; their first moment stays equal to one, so it does not converge to the
first moment zero of the limit. -/
theorem source_moments_not_preserved_by_other_modes :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
      (∀ n, Measurable (X n)) ∧ (∀ n (r : ℝ≥0∞), MemLp (X n) r P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0)) ∧
      SourceProbabilityConverges P X 0 ∧
      TendstoInDistribution X atTop 0 (fun _ => P) P ∧
      (∀ n, ∫ ω, X n ω ∂P = 1) ∧ ∫ ω, (0 : ℝ → ℝ) ω ∂P = 0 ∧
      ¬ Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, (0 : ℝ → ℝ) ω ∂P)) := by
  let P : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let X := sourceUniformShrinkingSpike (id : ℝ → ℝ)
  have hU : HasLaw (id : ℝ → ℝ) (volume.restrict (Icc 0 1)) P := HasLaw.id
  have hm (n : ℕ) : Measurable (X n) :=
    measurable_const.indicator (measurableSet_Icc.preimage measurable_id)
  have hL (n : ℕ) (r : ℝ≥0∞) : MemLp (X n) r P :=
    (memLp_const _).indicator ((measurableSet_Icc (a := (0:ℝ))).preimage measurable_id).nullMeasurableSet
  obtain ⟨-, hprob, habs, -⟩ := source_uniform_spike_convergence P id measurable_id hU
  have hnn (n : ℕ) (ω : ℝ) : 0 ≤ X n ω :=
    indicator_nonneg (fun _ _ => by positivity) ω
  have hint (n : ℕ) : ∫ ω, X n ω ∂P = 1 := by
    rw [← habs n]
    exact integral_congr_ae (ae_of_all _ fun ω => (abs_of_nonneg (hnn n ω)).symm)
  have hpos : ∀ᵐ ω ∂P, ω ∈ Ioc (0 : ℝ) 1 := by
    have hP : P = volume.restrict (Ioc 0 1) := Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hP]
    exact ae_restrict_mem measurableSet_Ioc
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
    filter_upwards [hpos] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hω.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hnot : ω ∉ Icc 0 (1 / ((n : ℝ) + 1)) := fun h => by linarith [h.2]
    change 0 = (id ⁻¹' Icc 0 (1 / ((n : ℝ) + 1))).indicator _ ω
    rw [indicator_of_notMem (by simpa using hnot)]
  have hlaw := (convergence_relations_independent P X 0 hm measurable_const
    (p := 1) (q := 1) le_rfl le_rfl).2.2.2 hprob
  refine ⟨P, inferInstance, X, hm, hL, hae, hprob, hlaw, hint, by simp, ?_⟩
  intro h
  simp only [hint] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  simp at this

end ProSto.Basics
