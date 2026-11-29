import ProSto.Gaussian.SourceKalmanConditionalBayes
import ProSto.Gaussian.SourceKalmanObservationGivenHistory

/-! Original-space Gaussian prediction conditional on the full recorded
observation history in the scalar Kalman recurrence. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

private def stateFromPrefix (a : ℝ) {N : ℕ} (z : Fin N → ℝ) (j : ℕ) : ℝ :=
  gaussianARFromInnovations a (fun k (f : Fin N → ℝ) => if h : k<N then f ⟨k,h⟩ else 0) j z

private lemma measurable_stateFromPrefix (a : ℝ) (N j : ℕ) : Measurable (@stateFromPrefix a N · j) := by
  induction j with
  | zero =>
    by_cases h : 0<N
    · simpa [stateFromPrefix,gaussianARFromInnovations,h] using measurable_pi_apply (⟨0,h⟩ : Fin N)
    · simp [stateFromPrefix,gaussianARFromInnovations,h]
  | succ k ih =>
    change Measurable (fun f => a*stateFromPrefix a f k + (if h : k+1<N then f ⟨k+1,h⟩ else 0))
    by_cases h : k+1<N
    · simp only [dite_eq_left h]
      exact (measurable_const.mul ih).add (measurable_pi_apply (⟨k+1,h⟩ : Fin N))
    · simp only [dite_eq_right h,add_zero]
      exact measurable_const.mul ih

private lemma stateFromPrefix_eq {Ω : Type*} (a : ℝ) (W : ℕ → Ω → ℝ) (N j : ℕ)
    (hj : j<N) (ω : Ω) :
    stateFromPrefix a (fun i : Fin N => W i.val ω) j = gaussianARFromInnovations a W j ω := by
  induction j with
  | zero => simp [stateFromPrefix,gaussianARFromInnovations,hj]
  | succ k ih =>
    change a * stateFromPrefix a (fun i : Fin N => W i.val ω) k +
      (if h : k+1<N then W (k+1) ω else 0) = _
    rw [dite_eq_left hj,ih (by omega)]
    rfl

/-- The next state noise is independent of the entire observation history
through n together with Xₙ on the original source probability space. -/
theorem kalman_next_state_noise_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (V W : ℕ → Ω → ℝ) (hV : ∀ n, Measurable (V n)) (hW : ∀ n, Measurable (W n))
    (hi : iIndepFun W P) (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P) (n : ℕ) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    let T := fun ω (i : Fin (n+1)) => Y i.val ω
    IndepFun (fun ω => (T ω,X n ω)) (W (n+1)) P := by
  intro X Y T
  let D := fun ω k => V k ω
  let hs (p : (ℕ → ℝ) × (Fin (n+1) → ℝ)) :=
    ((fun i : Fin (n+1) => stateFromPrefix a p.2 i.val + p.1 i.val),stateFromPrefix a p.2 n)
  have mhs : Measurable hs := (Measurable.of_eval fun (i : Fin (n+1)) =>
    ((measurable_stateFromPrefix a (n+1) i.val).comp measurable_snd).add
      ((measurable_pi_apply i.val).comp measurable_fst)).prodMk ((measurable_stateFromPrefix a (n+1) n).comp measurable_snd)
  have h := (kalman_fresh_noise_independent P W D hW (Measurable.of_eval hV) hi hind (n+1)).comp mhs measurable_id
  have heq : (fun ω => hs (D ω,fun i : Fin (n+1) => W i.val ω)) = (fun ω => (T ω,X n ω)) := by
    funext ω
    apply Prod.ext
    · funext i
      exact congrArg (·+V i.val ω) (stateFromPrefix_eq a W (n+1) i.val i.isLt ω)
    · exact stateFromPrefix_eq a W (n+1) n (by omega) ω
  exact heq ▸ h

/-- The source induction step: a Gaussian posterior of Xₙ given Y₀,…,Yₙ
gives the predicted Gaussian law of Xₙ₊₁ given that same observation history. -/
theorem kalman_prediction_given_history
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (v σ2 : ℝ≥0) (V W : ℕ → Ω → ℝ) (hV : ∀ n, Measurable (V n)) (hW : ∀ n, Measurable (W n))
    (hi : iIndepFun W P) (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hlaw : ∀ n, HasLaw (W n) (gaussianReal 0 σ2) P) (n : ℕ)
    (m : (Fin (n+1) → ℝ) → ℝ) (hm : Measurable m) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    let T := fun ω (i : Fin (n+1)) => Y i.val ω
    (condDistrib (X n) T P =ᵐ[P.map T] fun t => gaussianReal (m t) v) →
    (condDistrib (X (n+1)) T P =ᵐ[P.map T] fun t => gaussianReal (a*m t) (NNReal.mk (a^2) (sq_nonneg _)*v+σ2)) := by
  intro X Y T hprior
  have mX (j : ℕ) : Measurable (X j) := by
    induction j with
    | zero => exact hW 0
    | succ j ih => exact (measurable_const.mul ih).add (hW _)
  have mT : Measurable T := Measurable.of_eval fun (i : Fin (n+1)) => (mX i.val).add (hV i.val)
  let Z := fun ω => X n ω-m (T ω)
  let E := W (n+1)
  let R := fun ω => a*Z ω+E ω
  have mz : Measurable Z := (mX n).sub (hm.comp mT)
  have me : Measurable E := hW _
  have hr : Measurable R := (measurable_const.mul mz).add me
  have ⟨htz,hz⟩ := kalman_gaussian_residual_of_conditional_law P T (X n) m v mT (mX _) hm hprior
  have hf := kalman_next_state_noise_independent P a V W hV hW hi hind n
  have htze : IndepFun (fun ω => (T ω,Z ω)) E P := hf.comp
    (measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))) measurable_id
  have htr : IndepFun T R P := (kalman_independent_history_and_noise_pair mT mz me htz htze).comp
    measurable_id ((measurable_const.mul measurable_fst).add measurable_snd)
  have hze : IndepFun (fun ω => a*Z ω) E P := htze.comp (measurable_const.mul measurable_snd) measurable_id
  have hrlaw := gaussianReal_add_gaussianReal_of_indepFun hze (gaussianReal_const_mul hz a) (hlaw (n+1))
  have hl : P.map R = gaussianReal 0 (NNReal.mk (a^2) (sq_nonneg _)*v+σ2) := by
    change P.map ((fun ω => a*Z ω)+E) = _
    rw [show a * 0 + 0 = 0 by ring] at hrlaw
    exact hrlaw
  have hc := condDistrib_eq_shiftKernel_of_independent_residual T R (X (n+1)) mT hr (mX _)
    (fun t => a*m t) (measurable_const.mul hm) htr (fun ω => by
      change a*X n ω + W (n+1) ω = a*m (T ω)+(a*(X n ω-m (T ω))+W (n+1) ω)
      ring)
  filter_upwards [hc] with t ht
  rw [ht,regressionShiftKernel_apply,hl,gaussianReal_map_const_add,zero_add]

end ProSto.Gaussian
