import ProSto.Gaussian.SourceKalmanPredictionGivenHistory

/-! The actual posterior recursion through all finite observation histories
in the scalar Kalman exam, with the squared-coefficient variance correction. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

/-- The posterior and predicted variance from the squared-coefficient update. -/
def kalmanPosteriorVar (a : ℝ) (s u : ℝ≥0) : ℕ → ℝ≥0
  | 0 => s*u/(s+u)
  | n+1 =>
    let d := NNReal.mk (a^2) (sq_nonneg a)*kalmanPosteriorVar a s u n+s
    d*u/(d+u)

/-- Updated mean as a function of precisely the n+1 observations. -/
def kalmanPosteriorMean (a : ℝ) (s u : ℝ≥0) : (n : ℕ) → (Fin (n+1) → ℝ) → ℝ
  | 0, y => (s:ℝ)/((s:ℝ)+u)*y 0
  | n+1, y =>
    let d := NNReal.mk (a^2) (sq_nonneg a)*kalmanPosteriorVar a s u n+s
    let pred := a*kalmanPosteriorMean a s u n (fun i => y i.castSucc)
    pred+(d:ℝ)/((d:ℝ)+u)*(y (Fin.last (n+1))-pred)

private lemma measurable_kalmanPosteriorMean (a : ℝ) (s u : ℝ≥0) (n : ℕ) :
    Measurable (kalmanPosteriorMean a s u n) := by
  induction n with
  | zero => exact measurable_const.mul (measurable_pi_apply 0)
  | succ n ih =>
    have hcut : Measurable (fun (y : Fin (n+2) → ℝ) (i : Fin (n+1)) => y i.castSucc) :=
      Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    have hp : Measurable (fun y : Fin (n+2) → ℝ => a*kalmanPosteriorMean a s u n (fun i => y i.castSucc)) := measurable_const.mul (ih.comp hcut)
    exact hp.add (measurable_const.mul ((measurable_pi_apply _).sub hp))

private theorem recodeGaussianConditional
    {Ω H J : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace J]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ) (T : Ω → H) (T' : Ω → J)
    (m : H → ℝ) (v : ℝ≥0) (f : H → J) (g : J → H)
    (hX : Measurable X) (hT : Measurable T) (hJ : Measurable T') (hm : Measurable m)
    (hf : Measurable f) (hg : Measurable g) (hF : ∀ ω, f (T ω)=T' ω) (hG : ∀ ω, g (T' ω)=T ω)
    (hprior : condDistrib X T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) :
    condDistrib X T' P =ᵐ[P.map T'] fun t => gaussianReal (m (g t)) v := by
  let R := fun ω => X ω-m (T ω)
  have ⟨hI,hL⟩ := kalman_gaussian_residual_of_conditional_law P T X m v hT hX hm hprior
  have hi : IndepFun T' R P := by
    have h : f ∘ T = T' := funext hF
    exact h ▸ hI.comp hf measurable_id
  have hc := condDistrib_eq_shiftKernel_of_independent_residual T' R X hJ
    (hX.sub (hm.comp hT)) hX (m ∘ g) (hm.comp hg) hi (fun ω => by
      change X ω=m (g (T' ω))+(X ω-m (T ω))
      rw [hG]; ring)
  filter_upwards [hc] with t ht
  rw [ht,regressionShiftKernel_apply,hL.map_eq,gaussianReal_map_const_add,zero_add]
  rfl

/-- Actual posterior of the hidden state given every observation through n
on its original space. All n and both nonnegative noise variances are covered,
including perfect observations, deterministic state, and the double-zero case. -/
theorem kalman_exam_all_time_posterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W : ℕ → Ω → ℝ) (mV : ∀ k, Measurable (V k)) (mW : ∀ k, Measurable (W k))
    (hiV : iIndepFun V P) (hiW : iIndepFun W P)
    (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hV : ∀ k, HasLaw (V k) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : ∀ k, HasLaw (W k) (gaussianReal 0 (σ^2).toNNReal) P) (n : ℕ) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    let u := (τ^2).toNNReal
    let s := (σ^2).toNNReal
    let T := fun ω (i : Fin (n+1)) => Y i.val ω
    condDistrib (X n) T P =ᵐ[P.map T] fun t =>
      gaussianReal (kalmanPosteriorMean a s u n t) (kalmanPosteriorVar a s u n) := by
  intro X Y u s T
  let H (j : ℕ) := fun ω (i : Fin (j+1)) => Y i.val ω
  have mx (j : ℕ) : Measurable (X j) := by
    induction j with
    | zero => exact mW 0
    | succ j ih => exact (measurable_const.mul ih).add (mW _)
  have my (j : ℕ) : Measurable (Y j) := (mx j).add (mV j)
  have mh (j : ℕ) : Measurable (H j) := Measurable.of_eval fun i => my i.val
  change condDistrib (X n) (H n) P =ᵐ[P.map (H n)] _
  induction n with
  | zero =>
    have h := kalman_centered_sum_conditional_law P (W 0) (V 0) (mW 0) (mV 0)
      ((hind.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).symm) s u (hW 0) (hV 0)
    have hv : ((s:ℝ)*u/((s:ℝ)+u)).toNNReal = s*u/(s+u) := by
      apply NNReal.eq
      simp [Real.coe_toNNReal] <;> positivity
    rw [hv] at h
    exact recodeGaussianConditional (X 0) (Y 0) (H 0) (fun y => (s:ℝ)/((s:ℝ)+u)*y) _
      (fun y (_ : Fin 1) => y) (fun y => y 0) (mx _) (my _) (mh _) (measurable_const.mul measurable_id)
      (Measurable.of_eval fun _ => measurable_id) (measurable_pi_apply _) (fun ω => by funext i; fin_cases i; rfl)
      (fun _ => rfl) h
  | succ n ih =>
    let m := kalmanPosteriorMean a s u n
    let d := NNReal.mk (a^2) (sq_nonneg a)*kalmanPosteriorVar a s u n+s
    let m' := fun t => a*m t
    have hm : Measurable m := measurable_kalmanPosteriorMean a s u n
    have hpred := kalman_prediction_given_history P a (kalmanPosteriorVar a s u n) s V W mV mW hiW hind
      hW n m hm ih
    have hobs := kalman_observation_given_history_and_state P a τ V W mV mW hiV hind hV (n+1)
    have hb := kalman_conditional_gaussian_bayes P (H n) (X (n+1)) (Y (n+1)) m' d u (mh _) (mx _)
      (my _) (measurable_const.mul hm) hpred hobs
    let M (p : (Fin (n+1) → ℝ) × ℝ) := m' p.1+(d:ℝ)/((d:ℝ)+u)*(p.2-m' p.1)
    have mM : Measurable M :=
      let hp := (measurable_const.mul hm).comp measurable_fst
      hp.add (measurable_const.mul (measurable_snd.sub hp))
    have hv : ((d:ℝ)*u/((d:ℝ)+u)).toNNReal = d*u/(d+u) := by
      apply NNReal.eq
      simp [Real.coe_toNNReal] <;> positivity
    dsimp only at hb
    rw [hv] at hb
    let join (p : (Fin (n+1) → ℝ) × ℝ) : Fin (n+2) → ℝ := Fin.snoc p.1 p.2
    let split (z : Fin (n+2) → ℝ) := ((fun i : Fin (n+1) => z i.castSucc),z (Fin.last (n+1)))
    have mjoin : Measurable join := by
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [join] using (measurable_snd : Measurable (Prod.snd (α := Fin (n+1) → ℝ) (β := ℝ)))
      · simp only [join,Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_fst (β := ℝ))
    have msplit : Measurable split := (Measurable.of_eval fun (i : Fin (n+1)) =>
      measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
    exact recodeGaussianConditional (X (n+1)) (fun ω => (H n ω,Y (n+1) ω)) (H (n+1))
      M _ join split (mx _) ((mh n).prodMk (my _)) (mh _) mM mjoin msplit
      (fun ω => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [join,H]
        · simp [join,H])
      (fun ω => rfl) hb

/-- The same posterior law for any hidden state and observed process given
by the source equations almost surely on the original noise space. -/
theorem kalman_exam_original_posterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ σ : ℝ) (V W X Y : ℕ → Ω → ℝ) (mV : ∀ k, Measurable (V k)) (mW : ∀ k, Measurable (W k))
    (hiV : iIndepFun V P) (hiW : iIndepFun W P)
    (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hV : ∀ k, HasLaw (V k) (gaussianReal 0 (τ^2).toNNReal) P)
    (hW : ∀ k, HasLaw (W k) (gaussianReal 0 (σ^2).toNNReal) P)
    (h0 : X 0 =ᵐ[P] W 0) (hx : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = a*X n ω + W (n+1) ω)
    (hy : ∀ n, ∀ᵐ ω ∂P, Y n ω = X n ω+V n ω) (n : ℕ) :
    let T := fun ω (i : Fin (n+1)) => Y i.val ω
    let u := (τ^2).toNNReal
    let s := (σ^2).toNNReal
    condDistrib (X n) T P =ᵐ[P.map T] fun t =>
      gaussianReal (kalmanPosteriorMean a s u n t) (kalmanPosteriorVar a s u n) := by
  intro T u s
  have he := (kalman_exam_state_observation_model P a V W).2.2.2 X Y h0 hx hy
  have hex : X n =ᵐ[P] gaussianARFromInnovations a W n := he.mono fun ω hh => (hh n).1
  have hey : T =ᵐ[P] fun ω (i : Fin (n+1)) => kalmanExamObservation a V W i.val ω :=
    he.mono fun ω hh => funext fun i => (hh i.val).2
  rw [condDistrib_congr hex hey,Measure.map_congr hey]
  exact kalman_exam_all_time_posterior P a τ σ V W mV mW hiV hiW hind hV hW n

/-- The corrected variance recursion, the source's gain αₙ/τ² for positive
measurement variance, and its precision expressions where both variances
are positive. All formulas refer to the same deterministic estimator. -/
theorem kalman_posterior_update_displays (a : ℝ) (s u : ℝ≥0) (n : ℕ) (y : Fin (n+2) → ℝ) :
    let α := (kalmanPosteriorVar a s u (n+1) : ℝ)
    let αprev := (kalmanPosteriorVar a s u n : ℝ)
    let d := a^2*αprev+s
    let p := a*kalmanPosteriorMean a s u n (fun i => y i.castSucc)
    let Ynew := y (Fin.last (n+1))
    let M := kalmanPosteriorMean a s u (n+1) y
    α = (a^2*αprev*(u:ℝ)+(s:ℝ)*u)/(d+u) ∧
    (0<u → M=p+α/u*(Ynew-p)) ∧
    (0<d → 0<u → α⁻¹=d⁻¹+(u:ℝ)⁻¹ ∧ M=α*(p/d+Ynew/u)) := by
  intro α αprev d p Ynew M
  have hα : α=d*u/(d+u) := by simp [α,kalmanPosteriorVar,d,αprev,NNReal.coe_mk]
  have hM : M=p+d/(d+u)*(Ynew-p) := by simp [M,kalmanPosteriorMean,p,d,αprev,Ynew,NNReal.coe_mk]
  have hd : 0≤d := by dsimp [d]; positivity
  refine ⟨?_,?_,?_⟩
  · rw [hα]
    dsimp [d]
    ring
  · intro hu
    rw [hM,hα]
    have hU : (0:ℝ)<u := hu
    have hsum : 0<d+u := by linarith
    field_simp
  · intro hp hu
    rw [hM,hα]
    have hU : (0:ℝ)<u := hu
    have hsum : 0<d+u := by positivity
    constructor <;> field_simp <;> ring

end ProSto.Gaussian
