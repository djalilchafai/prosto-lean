import ProSto.Gaussian.SourceKalmanConditionalDensityProof
import ProSto.Gaussian.SourceKalmanAllTimePosterior
import ProSto.Gaussian.SourceKalmanStateObservation
import ProSto.Gaussian.SourceKalmanConditionalBayes
import ProSto.Gaussian.MaxwellIsotropicGaussianDensity

/-! # Kalman bridges for the v2 source (partiel 2024-2025)

Consolidation of bridge results first proved in the audit probes
`v2j-kalman-delta-author.lean`, `v2k-kalman-model-author.lean` and
`v2k-kalman-model-review.lean` (batch v2c-kalman-bridges).

* `nondeg_forces_prior_var_ne_zero`, `nondeg_history_abs_cont`: the notion
  "non dégénéré" (law of (X, Y_0..Y_{n-1}) absolutely continuous w.r.t. Lebesgue
  measure on ℝ × ℝ^n) forces γ² ≠ 0 and a Lebesgue density for the history.
* `kalman_v2_question2`: Question 2 of partiel-prosto-2024-2025.tex l.272-284
  with exactly its hypotheses.
* `kalman_history_nondegenerate`: in the exam model (l.255-268), σ² > 0 makes
  (X_n, Y_0..Y_{n-1}) non-degenerate for every n.
* `kalmanV2_post_var_pos`, `kalmanV2_params_of_pos`: positivity of the variance
  parameters under τ, σ > 0.
* `kalman_v2_en_deduire_hypotheses`: in the exam model with τ, σ > 0, the
  hypotheses of `kalman_v2_question2` hold at every time n.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Gaussian

/-- Bridge 1 (partiel-prosto-2024-2025.tex l.272-276): "non dégénéré" (law of
(X, Y_0..Y_{n-1}) absolutely continuous w.r.t. Lebesgue measure on ℝ × ℝ^n,
equivalently invertible covariance by the course theorem gaudens) together with
Loi(X | Y_0..Y_{n-1}) = N(μ, γ²) forces γ² ≠ 0. -/
theorem nondeg_forces_prior_var_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (T : Ω → (Fin n → ℝ)) (X : Ω → ℝ) (m : (Fin n → ℝ) → ℝ)
    (v : ℝ≥0) (hT : Measurable T) (hX : Measurable X) (hm : Measurable m)
    (hnd : P.map (fun ω => (X ω, T ω)) ≪ (volume : Measure (ℝ × (Fin n → ℝ))))
    (hc : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) : v ≠ 0 := by
  rintro rfl
  have hc' : condDistrib X T P =ᵐ[P.map T] fun t => Measure.dirac (m t) := by
    simpa only [gaussianReal_zero_var] using hc
  -- X = m ∘ T a.s.
  have hg : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 = m p.1} :=
    measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)
  have h : ∀ᵐ p ∂(P.map T ⊗ₘ condDistrib X T P), p.2 = m p.1 := by
    apply (Measure.ae_compProd_iff hg).mpr
    filter_upwards [hc'] with t ht
    rw [ht]; simp
  rw [compProd_map_condDistrib hT.aemeasurable hX.aemeasurable] at h
  have hae : ∀ᵐ ω ∂P, X ω = m (T ω) := ae_of_ae_map (hT.prodMk hX).aemeasurable h
  -- graph is Lebesgue-null
  let G : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = m p.2}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_fst (hm.comp measurable_snd)
  have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) G = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hG]
    simp [G, Set.preimage]
  have h1 : P.map (fun ω => (X ω, T ω)) G = 1 := by
    rw [Measure.map_apply (hX.prodMk hT) hG]
    apply (prob_compl_eq_zero_iff ((hX.prodMk hT) hG)).mp
    have := ae_iff.mp hae
    simpa [G, Set.compl_def] using this
  have h0 := hnd hvol
  rw [h1] at h0
  exact one_ne_zero h0

/-- Bridge 2: if (X, history) is non-degenerate (Lebesgue-absolutely-continuous
law), then the history marginal is Lebesgue-absolutely-continuous. -/
theorem nondeg_history_abs_cont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (T : Ω → (Fin n → ℝ)) (X : Ω → ℝ)
    (hT : Measurable T) (hX : Measurable X)
    (hnd : P.map (fun ω => (X ω, T ω)) ≪ (volume : Measure (ℝ × (Fin n → ℝ)))) :
    P.map T ≪ (volume : Measure (Fin n → ℝ)) := by
  intro s hs
  have hms : MeasurableSet (toMeasurable volume s) := measurableSet_toMeasurable _ _
  have hz : (volume : Measure (Fin n → ℝ)) (toMeasurable volume s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  have hprod : (volume : Measure (ℝ × (Fin n → ℝ))) (Set.univ ×ˢ toMeasurable volume s) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hz, mul_zero]
  have h := hnd hprod
  rw [Measure.map_apply (hX.prodMk hT) (MeasurableSet.univ.prod hms)] at h
  apply measure_mono_null (subset_toMeasurable volume s)
  rw [Measure.map_apply hT hms]
  simpa [Set.preimage] using h

/-- Question 2 of partiel-prosto-2024-2025.tex (l.272-284), exactly: non-degenerate (X, Y_0..Y_{n-1}),
Loi(X | hist) = N(μ(hist), γ²), Loi(Y | X, hist) = N(X, δ²), with δ² > 0 (the
printed conclusion contains 1/δ²). Then γ² > 0 is forced, the printed precision
formula holds, and all densities of the solution display (l.599-606) exist:
f_{hist}, f_{X,hist}, f_{X,hist,Y}, f_{hist,Y} w.r.t. Lebesgue measure. Here
`T` is the history (Y_0, …, Y_{n-1}), `m` = μ, `v` = γ², `u` = δ², and
`r` = ρ² = (1/γ² + 1/δ²)⁻¹. -/
theorem kalman_v2_question2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (T : Ω → (Fin n → ℝ)) (X Y : Ω → ℝ)
    (m : (Fin n → ℝ) → ℝ) (v u : ℝ≥0) (hu : 0 < u)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y) (hm : Measurable m)
    (hnd : P.map (fun ω => (X ω, T ω)) ≪ (volume : Measure (ℝ × (Fin n → ℝ))))
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v)
    (hlik : condDistrib Y (fun ω => (T ω,X ω)) P =ᵐ[P.map (fun ω => (T ω,X ω))]
        fun p => gaussianReal p.2 u) :
    let r : ℝ := ((v:ℝ)⁻¹+(u:ℝ)⁻¹)⁻¹
    let q := (P.map T).rnDeriv volume
    0 < v ∧
    (condDistrib X (fun ω => (T ω,Y ω)) P =ᵐ[P.map (fun ω => (T ω,Y ω))]
      fun p => gaussianReal (r*(m p.1/v+p.2/u)) r.toNNReal) ∧
    P.map T = (volume : Measure (Fin n → ℝ)).withDensity q ∧
    (P.map (fun ω => (T ω,X ω))=((volume : Measure (Fin n → ℝ)).prod volume).withDensity
      (fun p => q p.1*gaussianPDF (m p.1) v p.2)) ∧
    (P.map (fun ω => ((T ω,X ω),Y ω))=(((volume : Measure (Fin n → ℝ)).prod volume).prod volume).withDensity
      (fun p => q p.1.1*(gaussianPDF (m p.1.1) v p.1.2 * gaussianPDF p.1.2 u p.2))) ∧
    (P.map (fun ω => (T ω,Y ω))=((volume : Measure (Fin n → ℝ)).prod volume).withDensity
      (fun p => q p.1*gaussianPDF (m p.1) (v+u) p.2)) := by
  intro r q
  have hv : 0 < v := pos_iff_ne_zero.mpr (nondeg_forces_prior_var_ne_zero T X m v hT hX hm hnd hprior)
  have hac := nondeg_history_abs_cont T X hT hX hnd
  have hν : P.map T = (volume : Measure (Fin n → ℝ)).withDensity q :=
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  obtain ⟨h1,h2,h3⟩ := kalman_dominated_history_joint_densities P T X Y m v u hv hu hT hX hY hm
    hprior hlik volume q (Measure.measurable_rnDeriv _ _) hν
  exact ⟨hv, kalman_conditional_gaussian_precision P T X Y m v u hv hu hT hX hY hm hprior hlik,
    hν, h1, h2, h3⟩

/-- Closed form of the AR(1) recursion X_k = a X_{k-1} + W_k, X_0 = W_0. -/
theorem kalmanV2_ar_sum {Ω : Type*} (a : ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    gaussianARFromInnovations a W k ω = ∑ j ∈ Finset.range (k+1), a^(k-j) * W j ω := by
  induction k with
  | zero => simp [gaussianARFromInnovations]
  | succ k ih =>
    change a * gaussianARFromInnovations a W k ω + W (k+1) ω = _
    rw [ih, Finset.sum_range_succ (f := fun j => a^(k+1-j) * W j ω), Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [show k+1-j = (k-j)+1 by omega, pow_succ]
    ring

/-- Lower-triangular innovation matrix: entry (i, j) is a^(i-j) for j ≤ i. -/
noncomputable def kalmanV2_arMat (a : ℝ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => if j ≤ i then a^(i.val - j.val) else 0

/-- The innovation matrix is unipotent lower triangular. -/
theorem kalmanV2_arMat_det (a : ℝ) (n : ℕ) : (kalmanV2_arMat a n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [kalmanV2_arMat]
  · intro i j hij
    have : i < j := hij
    simp [kalmanV2_arMat, not_le.mpr this]

/-- The innovation matrix maps (W_0..W_n) to (X_0..X_n). -/
theorem kalmanV2_arMat_mulVec {Ω : Type*} (a : ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin (n+1)) :
    (kalmanV2_arMat a n).mulVec (fun j : Fin (n+1) => W j.val ω) i = gaussianARFromInnovations a W i.val ω := by
  rw [kalmanV2_ar_sum, Matrix.mulVec, dotProduct]
  simp only [kalmanV2_arMat, ite_mul, zero_mul, Fin.le_iff_val_le_val]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then a^(i.val-j) * W j ω else 0) (n+1)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro j _; rfl

/-- Exam model (partiel-prosto-2024-2025.tex l.255-268, where τ, σ > 0): the
vector (X_n, Y_0, …, Y_{n-1}) is non-degenerate, i.e. its law is absolutely
continuous w.r.t. Lebesgue measure on ℝ × ℝ^n, for every n and every τ.
Only σ² > 0 is needed. For n = 0 this is the initialisation (X_0 alone). -/
theorem kalman_history_nondegenerate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a σ : ℝ) (V W : ℕ → Ω → ℝ) (mV : ∀ k, Measurable (V k)) (mW : ∀ k, Measurable (W k))
    (hiW : iIndepFun W P)
    (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hW : ∀ k, HasLaw (W k) (gaussianReal 0 (σ^2).toNNReal) P) (hσ : 0 < σ^2) (n : ℕ) :
    P.map (fun ω => (gaussianARFromInnovations a W n ω,
        fun i : Fin n => kalmanExamObservation a V W i.val ω))
      ≪ (volume : Measure (ℝ × (Fin n → ℝ))) := by
  set s := (σ^2).toNNReal
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  -- law of the innovation block
  let Wv : Ω → (Fin (n+1) → ℝ) := fun ω j => W j.val ω
  have mWv : Measurable Wv := Measurable.of_eval fun j => mW j.val
  have hpi : P.map Wv = Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 s) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (μ := P)
      (f := fun j : Fin (n+1) => W j.val) (fun j => (mW j.val).aemeasurable)).mp
      (hiW.precomp Fin.val_injective)
    rw [h]; congr 1; funext j; exact (hW j.val).map_eq
  have hWac : P.map Wv ≪ volume := by
    rw [hpi, gaussianReal_product_has_density (n+1) s hs]
    exact withDensity_absolutelyContinuous _ _
  -- linear triangular image
  let L := Matrix.toLin' (kalmanV2_arMat a n)
  have hdet : LinearMap.det L ≠ 0 := by rw [LinearMap.det_toLin', kalmanV2_arMat_det]; norm_num
  have mL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hLac : (P.map Wv).map L ≪ volume := by
    have h1 := hWac.map mL
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet] at h1
    exact h1.trans Measure.smul_absolutelyContinuous
  -- reorder: last coordinate first
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  let S : Ω → ℝ × (Fin n → ℝ) := fun ω => e (L (Wv ω))
  have mS : Measurable S := e.measurable.comp (mL.comp mWv)
  have hSac : P.map S ≪ volume := by
    have : P.map S = ((P.map Wv).map L).map e := by
      rw [Measure.map_map e.measurable mL, Measure.map_map (e.measurable.comp mL) mWv]; rfl
    rw [this, ← he.map_eq]
    exact hLac.map e.measurable
  -- measurement noise
  let N : Ω → ℝ × (Fin n → ℝ) := fun ω => (0, fun i : Fin n => V i.val ω)
  have mN : Measurable N := measurable_const.prodMk (Measurable.of_eval fun i => mV i.val)
  have hNS : IndepFun N S P := by
    have mg : Measurable (fun v : ℕ → ℝ => ((0 : ℝ), fun i : Fin n => v i.val)) :=
      measurable_const.prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
    have mh : Measurable (fun w : ℕ → ℝ => e (L (fun j : Fin (n+1) => w j.val))) :=
      e.measurable.comp (mL.comp (Measurable.of_eval fun j => measurable_pi_apply _))
    exact hind.comp mg mh
  have hsum : (fun ω => (gaussianARFromInnovations a W n ω,
        fun i : Fin n => kalmanExamObservation a V W i.val ω)) = fun ω => N ω + S ω := by
    funext ω
    have hL (i : Fin (n+1)) : L (Wv ω) i = gaussianARFromInnovations a W i.val ω := by
      simp only [L, Matrix.mulVecLin_apply]; exact kalmanV2_arMat_mulVec a W n ω i
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, N, S, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, zero_add]
      exact (hL (Fin.last n)).symm
    · funext i
      simp only [Prod.snd_add, Pi.add_apply, N, S, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.succAbove_last, kalmanExamObservation]
      rw [hL (Fin.castSucc i)]; simp [add_comm]
  rw [hsum]
  change P.map (N + S) ≪ _
  rw [hNS.map_add_eq_map_conv_map₀ mN.aemeasurable mS.aemeasurable]
  have : (volume : Measure (ℝ × (Fin n → ℝ))).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact Measure.conv_absolutelyContinuous hSac


/-- Under τ,σ>0 the Lean variance parameters are exactly τ², σ² and positive. -/
theorem kalmanV2_params_of_pos (τ σ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) :
    (0 : ℝ≥0) < (τ^2).toNNReal ∧ (0 : ℝ≥0) < (σ^2).toNNReal ∧
    ((τ^2).toNNReal : ℝ) = τ^2 ∧ ((σ^2).toNNReal : ℝ) = σ^2 :=
  ⟨Real.toNNReal_pos.mpr (by positivity), Real.toNNReal_pos.mpr (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)⟩

/-- γ² of the filtering step (predicted variance a²α_{n-1}+σ²) is a deterministic
positive constant, and every posterior variance α_n is positive, when s,u>0. -/
theorem kalmanV2_post_var_pos (a : ℝ) (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) :
    ∀ n, 0 < kalmanPosteriorVar a s u n ∧
      0 < NNReal.mk (a^2) (sq_nonneg a) * kalmanPosteriorVar a s u n + s := by
  intro n
  have key : ∀ n, 0 < kalmanPosteriorVar a s u n := by
    intro n
    induction n with
    | zero =>
      simp only [kalmanPosteriorVar]
      exact div_pos (mul_pos hs hu) (add_pos hs hu)
    | succ n ih =>
      simp only [kalmanPosteriorVar]
      have hd : 0 < NNReal.mk (a^2) (sq_nonneg a) * kalmanPosteriorVar a s u n + s :=
        add_pos_of_nonneg_of_pos (by positivity) hs
      exact div_pos (mul_pos hd hu) (add_pos hd hu)
  exact ⟨key n, add_pos_of_nonneg_of_pos (by positivity) hs⟩

/-- Measurability of the posterior mean as a function of the observations
(public copy of a private lemma of `SourceKalmanAllTimePosterior`). -/
theorem kalmanV2_measurable_posteriorMean (a : ℝ) (s u : ℝ≥0) (n : ℕ) :
    Measurable (kalmanPosteriorMean a s u n) := by
  induction n with
  | zero => exact measurable_const.mul (measurable_pi_apply 0)
  | succ n ih =>
    have hcut : Measurable (fun (y : Fin (n+2) → ℝ) (i : Fin (n+1)) => y i.castSucc) :=
      Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    have hp : Measurable (fun y : Fin (n+2) → ℝ =>
        a*kalmanPosteriorMean a s u n (fun i => y i.castSucc)) :=
      measurable_const.mul (ih.comp hcut)
    exact hp.add (measurable_const.mul ((measurable_pi_apply _).sub hp))

/-- "En déduire" (partiel-prosto-2024-2025.tex l.255-284): in the exam model
X_0 = W_0, X_{n+1} = a X_n + W_{n+1}, Y_n = X_n + V_n with τ, σ > 0, at every
time n the hypotheses of `kalman_v2_question2` hold for X = X_n, history
T = (Y_0, …, Y_{n-1}) and Y = Y_n: the vector (X_n, T) is non-degenerate,
Loi(X_n | T) = N(μ(T), γ²) with a measurable μ and a deterministic constant
γ² > 0 (γ² = σ² for n = 0, γ² = a²α_{n-1} + σ² for n ≥ 1), and
Loi(Y_n | T, X_n) = N(X_n, δ²) with δ² = τ² > 0. -/
theorem kalman_v2_en_deduire_hypotheses
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W : ℕ → Ω → ℝ) (mV : ∀ k, Measurable (V k)) (mW : ∀ k, Measurable (W k))
    (hiV : iIndepFun V P) (hiW : iIndepFun W P)
    (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hV : ∀ k, HasLaw (V k) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : ∀ k, HasLaw (W k) (gaussianReal 0 (σ^2).toNNReal) P)
    (hτ : 0 < τ) (hσ : 0 < σ) (n : ℕ) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    let T := fun ω (i : Fin n) => Y i.val ω
    ∃ (m : (Fin n → ℝ) → ℝ) (v : ℝ≥0), Measurable m ∧ 0 < v ∧
      0 < (τ^2).toNNReal ∧
      P.map (fun ω => (X n ω, T ω)) ≪ (volume : Measure (ℝ × (Fin n → ℝ))) ∧
      (condDistrib (X n) T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) ∧
      (condDistrib (Y n) (fun ω => (T ω, X n ω)) P =ᵐ[P.map (fun ω => (T ω, X n ω))]
        fun p => gaussianReal p.2 (τ^2).toNNReal) := by
  intro X Y T
  obtain ⟨hu, hs, -, -⟩ := kalmanV2_params_of_pos τ σ hτ hσ
  have hnd := kalman_history_nondegenerate P a σ V W mV mW hiW hind hW (by positivity) n
  have hlik := kalman_observation_given_history_and_state P a τ V W mV mW hiV hind hV n
  cases n with
  | zero =>
    refine ⟨fun _ => 0, (σ^2).toNNReal, measurable_const, hs, hu, hnd, ?_, hlik⟩
    have hTc : T = fun _ => (fun i : Fin 0 => Fin.elim0 i) :=
      funext fun _ => funext fun i => Fin.elim0 i
    have hc := condDistrib_eq_shiftKernel_of_independent_residual (P := P) T (X 0) (X 0)
      (by rw [hTc]; exact measurable_const) (mW 0) (mW 0) (fun _ => (0 : ℝ)) measurable_const
      (by rw [hTc]; exact indepFun_const_left _ _) (fun ω => (zero_add _).symm)
    filter_upwards [hc] with t ht
    rw [ht, regressionShiftKernel_apply, show X 0 = W 0 from rfl, (hW 0).map_eq,
      gaussianReal_map_const_add, zero_add]
  | succ k =>
    have hpost := kalman_exam_all_time_posterior P a τ σ V W mV mW hiV hiW hind hV hW k
    have hpred := kalman_prediction_given_history P a (kalmanPosteriorVar a (σ^2).toNNReal
      (τ^2).toNNReal k) (σ^2).toNNReal V W mV mW hiW hind hW k
      (kalmanPosteriorMean a (σ^2).toNNReal (τ^2).toNNReal k)
      (kalmanV2_measurable_posteriorMean a _ _ k) hpost
    exact ⟨_, _, measurable_const.mul (kalmanV2_measurable_posteriorMean a _ _ k),
      (kalmanV2_post_var_pos a _ _ hs hu k).2, hu, hnd, hpred, hlik⟩

end ProSto.Gaussian
