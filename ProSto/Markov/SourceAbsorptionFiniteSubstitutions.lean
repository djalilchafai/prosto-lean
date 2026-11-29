import ProSto.Markov.SourceEntranceAbsorptionVectors
import ProSto.Markov.AbsorptionPathProbabilityResidual

/-! The finite path expansion and its increasing-horizon limit in the
minimality proof, French lines 1267–1280. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace ProSto.Markov

variable {E : Type*}

/-- The weight of an actual n-step word staying outside F, including the
terminal value of the competing solution. The initial state is x. -/
noncomputable def avoidanceWordPayoff (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    {n : ℕ} (x : E) (w : Fin n → ↥(Fᶜ : Set E)) : ℝ≥0∞ :=
  let states : Fin (n+1) → E := Fin.cons x (fun i => (w i : E))
  (∏ i : Fin n, K (states i.castSucc) (w i)) * a (states (Fin.last n))

private theorem avoidanceWordPayoff_cons (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    {n : ℕ} (x : E) (y : ↥(Fᶜ : Set E)) (w : Fin n → ↥(Fᶜ : Set E)) :
    avoidanceWordPayoff K F a x (Fin.cons y w) = K x y * avoidanceWordPayoff K F a y w := by
  have he : (fun i => ((Fin.cons (α := fun _ : Fin (n+1) => ↥(Fᶜ : Set E)) y w i) : E)) =
      Fin.cons (α := fun _ : Fin (n+1) => E) (y : E) (fun i => (w i : E)) := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  simp only [avoidanceWordPayoff,Fin.prod_univ_succ,Fin.castSucc_zero,he,Fin.cons_zero,
    Fin.cons_succ,← Fin.succ_castSucc,show Fin.last (n+1) = (Fin.last n).succ from rfl,mul_assoc]

/-- The recursive remainder is the explicit sum over all n successive states
outside the target of the path-transition product times the terminal payoff. -/
theorem absorption_residual_as_word_sum (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    (n : ℕ) (x : E) (hx : x ∉ F) :
    finiteHittingResidual K F a n x =
      ∑' w : Fin n → ↥(Fᶜ : Set E), avoidanceWordPayoff K F a x w := by
  classical
  induction n generalizing x with
  | zero => simp [finiteHittingResidual,hx,avoidanceWordPayoff,Fin.last_zero]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥(Fᶜ : Set E))).tsum_eq,
      ENNReal.tsum_prod']
    change _ = ∑' y : ↥(Fᶜ : Set E), ∑' w : Fin n → ↥(Fᶜ : Set E),
      avoidanceWordPayoff K F a x (Fin.cons y w)
    simp_rw [avoidanceWordPayoff_cons,ENNReal.tsum_mul_left]
    have hc (y : ↥(Fᶜ : Set E)) := ih y y.property
    simp_rw [← hc]
    rw [tsum_subtype (Fᶜ : Set E) (fun y => K x y * finiteHittingResidual K F a n y)]
    simp only [finiteHittingResidual,hx,↓reduceIte]
    apply tsum_congr
    intro y
    by_cases hy : y ∈ F <;> simp [Set.indicator,hy]

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (F : Set E) (a : E → ℝ≥0∞)
  (ha : ∀ x ∈ F, a x = 1) (hstep : ∀ x ∉ F, a x = ∑' y, K x y * a y)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
include ha hstep in
/-- The first substitution splits the sum into a hit and a weighted
continuation outside F. -/
theorem absorption_solution_split (x : E) (hx : x ∉ F) :
    a x = (∑' y : F, K x y) + ∑' y : ↥(Fᶜ : Set E), K x y * a y := by
  classical
  rw [hstep x hx,tsum_subtype F (fun y => K x y),
    tsum_subtype (Fᶜ : Set E) (fun y => K x y * a y),← ENNReal.tsum_add]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ F <;> simp [Set.indicator,hy,ha]

private theorem firstHit_fiber_measurable (t : ℕ) :
    MeasurableSet {w : ℕ → E | sourcePathFirstHit F w = t} := by
  have he : {w : ℕ → E | sourcePathFirstHit F w = t} =
      {w : ℕ → E | w t ∈ F} ∩ ⋂ k ∈ Finset.range t, {w : ℕ → E | w k ∉ F} := by
    ext w
    simp [sourcePathFirstHit_eq_coe_iff]
  rw [he]
  have hf := (Set.to_countable F).measurableSet
  exact (hf.preimage (measurable_pi_apply t)).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hf.preimage (measurable_pi_apply k)).compl)

include ha hstep in
/-- Finite substitution separates the disjoint first-visit events at times
1,…,n from the actual remaining avoidance words, on the canonical path law.
The monotone first-entrance probabilities converge to the desired vector. -/
theorem absorption_finite_substitution_and_limit [DecidableEq E] (x : E) (hx : x ∉ F) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let p := fun n : ℕ => P {w | sourcePathFirstHit F w ≤ n}
    (∀ n, let ε := ∑' w : Fin n → ↥(Fᶜ : Set E), avoidanceWordPayoff K F a x w
      a x = (∑ t ∈ Finset.Icc 1 n, P {w | sourcePathFirstHit F w = t}) + ε ∧
      a x = p n + ε ∧ 0 ≤ ε ∧ p n ≤ a x) ∧
      Monotone p ∧ Tendsto p atTop (𝓝 (sourceFirstHitProbability K hK F x)) ∧
      ∀ t : ℕ, 0 < t → ∀ᵐ w ∂P,
        (sourcePathFirstHit F w = t ↔ w t ∈ F ∧ ∀ j, 0 < j → j < t → w j ∉ F) := by
  classical
  let P := (canonicalSourceLawFrom K hK x).measure
  let T := sourcePathFirstHit F
  let p := fun n : ℕ => P {w | T w ≤ n}
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have h0 : ∀ᵐ w ∂P, w 0 = x := by
    rw [ae_iff]
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2
    change (canonicalSourceLawFrom K hK x).measure {w | w 0 = x} = 1
    simp [canonicalSourceLawFrom_marginal,countableKernelPower]
  have hset (n : ℕ) : {w : ℕ → E | T w ≤ n} = pathHitSet n F := by
    ext w
    rw [Set.mem_ofPred_eq,← not_lt,sourcePathFirstHit_survival,not_not]
    rfl
  have hp (n : ℕ) : p n = finiteHittingRecurrence K F n x := by
    change (canonicalSourceLawFrom K hK x).measure {w | T w ≤ n} = _
    rw [hset,sourceDirichlet_canonical_eq_IT,homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
      K hK F (Set.to_countable F).measurableSet x n]
  have hn (n : ℕ) : p n = ∑ t ∈ Finset.Icc 1 n, P {w | T w = t} := by
    let H := fun t : ℕ => {w : ℕ → E | T w = t}
    have hd : (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint H := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun _ hi hj => hij (WithTop.coe_inj.mp (hi.symm.trans hj))
    rw [← measure_biUnion_finset hd (fun t _ => firstHit_fiber_measurable F t)]
    apply measure_congr
    filter_upwards [h0] with w hw
    apply propext
    simp only [Set.mem_iUnion,Finset.mem_Icc,Set.mem_ofPred_eq,H]
    cases ht : T w with
    | top => simp
    | coe t =>
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hx (hw ▸ ((sourcePathFirstHit_eq_coe_iff F w 0).1 ht).1)
      simp [Nat.one_le_iff_ne_zero,ht0]
  have hm : Monotone p := by
    intro n m hnm
    exact measure_mono (fun w (h : T w ≤ (n : WithTop ℕ)) => h.trans (WithTop.coe_le_coe.mpr hnm))
  have hsup : (⨆ n, p n) = sourceFirstHitProbability K hK F x := by
    simp_rw [hp]
    rw [sourceFirstHitProbability,← everHitSet_eq_firstHit_finite,
      homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence K hK F
        (Set.to_countable F).measurableSet]
  refine ⟨fun n => ?_,hm,hsup ▸ tendsto_atTop_iSup hm,fun t ht => ?_⟩
  · have he := finiteHittingRecurrence_add_residual_eq_solution K F a ha hstep n x
    rw [← hp,absorption_residual_as_word_sum K F a n x hx] at he
    exact ⟨by rw [hn n] at he; exact he.symm,he.symm,zero_le,he ▸ le_add_right le_rfl⟩
  · filter_upwards [h0] with w hw
    rw [sourcePathFirstHit_eq_coe_iff]
    constructor
    · rintro ⟨hv,hk⟩
      exact ⟨hv,fun j _ hj => hk j hj⟩
    · rintro ⟨hv,hk⟩
      refine ⟨hv,fun j hj => ?_⟩
      by_cases hz : j = 0
      · simpa [hz,hw] using hx
      · exact hk j (Nat.pos_of_ne_zero hz) hj

end ProSto.Markov
