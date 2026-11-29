import ProSto.Gaussian.SourceKalmanInitialConditionalLaws

/-! The scalar Kalman measurement kernel given both the complete previous
observation history and the hidden current state on the original space. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

private theorem indep_pair_from_product_law
    {Ω E F J : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace J]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → E} {B : Ω → F} {C : Ω → J}
    (ma : Measurable A) (mb : Measurable B) (mc : Measurable C)
    (ha : IndepFun A (fun ω => (B ω,C ω)) P) (hbc : IndepFun B C P) :
    IndepFun (fun ω => (A ω,B ω)) C P := by
  let e : (E × F) × J ≃ᵐ E × F × J := MeasurableEquiv.prodAssoc
  have hab : IndepFun A B P := ha.comp measurable_id measurable_fst
  have h := ha.map_prod_eq_prod_map_map ma.aemeasurable (mb.prodMk mc).aemeasurable
  rw [hbc.map_prod_eq_prod_map_map mb.aemeasurable mc.aemeasurable] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map (ma.prodMk mb).aemeasurable mc.aemeasurable,
    hab.map_prod_eq_prod_map_map ma.aemeasurable mb.aemeasurable]
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable ((ma.prodMk mb).prodMk mc)]
  exact h.trans (Measure.prodAssoc_prod (μ := P.map A) (ν := P.map B) (τ := P.map C)).symm

/-- At every time n the fresh iid noise is independent of the whole other
stream together with its own strict finite past. -/
theorem kalman_fresh_noise_independent
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → ℝ) (D : Ω → E) (mU : ∀ k, Measurable (U k)) (mD : Measurable D)
    (hi : iIndepFun U P) (hd : IndepFun D (fun ω k => U k ω) P) (n : ℕ) :
    IndepFun (fun ω => (D ω,fun i : Fin n => U i.val ω)) (U n) P := by
  let s : Finset ℕ := Finset.range n
  let t : Finset ℕ := {n}
  have hst : Disjoint s t := by simp [s,t]
  have h := hi.indepFun_finset s t hst mU
  let before (v : s → ℝ) (i : Fin n) := v ⟨i.val,Finset.mem_range.mpr i.isLt⟩
  let here (v : t → ℝ) := v ⟨n,by simp [t]⟩
  have mBefore : Measurable before := Measurable.of_eval fun _ => measurable_pi_apply _
  have mHere : Measurable here := measurable_pi_apply _
  have hn : IndepFun (fun ω (i : Fin n) => U i.val ω) (U n) P := h.comp mBefore mHere
  refine indep_pair_from_product_law (P := P) (B := fun ω (i : Fin n) => U i.val ω) mD (Measurable.of_eval fun (i : Fin n) => mU i.val) (mU n) ?_ hn
  let cut (u : ℕ → ℝ) := ((fun i : Fin n => u i.val),u n)
  exact hd.comp measurable_id (show Measurable cut from
    (Measurable.of_eval fun (i : Fin n) => measurable_pi_apply i.val).prodMk (measurable_pi_apply n))

private lemma state_stream_measurable (a : ℝ) (n : ℕ) :
    Measurable (gaussianARFromInnovations a (fun k (f : ℕ → ℝ) => f k) n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ k ih => exact (measurable_const.mul ih).add (measurable_pi_apply _)

private lemma state_on_stream {Ω : Type*} (a : ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianARFromInnovations a (fun j (w : ℕ → ℝ) => w j) n (fun j => W j ω) =
      gaussianARFromInnovations a W n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gaussianARFromInnovations,ih]

/-- The actual observation conditioning kernel uses the original probability
space, the hidden current state, and all n earlier observations. No
nonsingularity or stationarity requirement on the state stream is needed. -/
theorem kalman_observation_given_history_and_state
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a τ : ℝ) (V W : ℕ → Ω → ℝ) (hV : ∀ n, Measurable (V n)) (hW : ∀ n, Measurable (W n))
    (hi : iIndepFun V P) (hind : IndepFun (fun ω k => V k ω) (fun ω k => W k ω) P)
    (hlaw : ∀ n, HasLaw (V n) (gaussianReal 0 (τ^2).toNNReal) P) (n : ℕ) :
    let X := gaussianARFromInnovations a W
    let Y := kalmanExamObservation a V W
    let H := fun ω => ((fun i : Fin n => Y i.val ω),X n ω)
    condDistrib (Y n) H P =ᵐ[P.map H] fun h => gaussianReal h.2 (τ^2).toNNReal := by
  intro X Y H
  let D := fun ω j => W j ω
  have mD : Measurable D := Measurable.of_eval hW
  let st := gaussianARFromInnovations a (fun j (w : ℕ → ℝ) => w j)
  let history (p : (ℕ → ℝ) × (Fin n → ℝ)) := ((fun i : Fin n => st i.val p.1 + p.2 i),st n p.1)
  have mh : Measurable history := (Measurable.of_eval fun (i : Fin n) =>
    ((state_stream_measurable a i.val).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)).prodMk
    ((state_stream_measurable a n).comp measurable_fst)
  have hh : H = fun ω => history (D ω,fun i : Fin n => V i.val ω) := by
    funext ω
    apply Prod.ext
    · funext i
      exact congrArg (·+V i.val ω) (state_on_stream a W i.val ω).symm
    · exact (state_on_stream a W n ω).symm
  have mH : Measurable H := hh ▸ mh.comp (mD.prodMk (Measurable.of_eval fun (i : Fin n) => hV i.val))
  have hIV : IndepFun H (V n) P := by
    rw [hh]
    exact (kalman_fresh_noise_independent P V D hV mD hi hind.symm n).comp mh measurable_id
  have mX : Measurable (X n) := measurable_snd.comp mH
  have hc := condDistrib_eq_shiftKernel_of_independent_residual H (V n) (Y n) mH (hV n)
    (mX.add (hV n)) Prod.snd measurable_snd hIV (fun _ => rfl)
  filter_upwards [hc] with h hh
  rw [hh,regressionShiftKernel_apply,(hlaw n).map_eq,gaussianReal_map_const_add,zero_add]

end ProSto.Gaussian
