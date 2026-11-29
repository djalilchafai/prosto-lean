import ProSto.Markov.SourceEntranceAbsorptionVectors
import Mathlib.Probability.ConditionalProbability

/-! First-step conditioning in the absorption proof at lines 1259–1267. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (F : Set E)

/-- Closedness removes every outgoing cross-boundary term. On the complement,
the two source recursions use the same first-step row, with elapsed time one
for the mean. -/
theorem absorption_row_equations_and_no_exit :
    (sourceKernelClassClosed K hK F → ∀ x ∈ F, ∀ y ∉ F, K x y = 0) ∧
    (∀ x ∈ F, sourceFirstHitProbability K hK F x = 1 ∧ sourceFirstHitMean K hK F x = 0) ∧
    ∀ x ∉ F, sourceFirstHitProbability K hK F x =
        ∑' y, K x y * sourceFirstHitProbability K hK F y ∧
      sourceFirstHitMean K hK F x = 1 + ∑' y, K x y * sourceFirstHitMean K hK F y := by
  have h := absorption_full_source_theorem K hK F
  exact ⟨(closedSet_iff_no_exit_edge K hK F).1, fun x hx => ⟨h.probability_boundary x hx,
    h.mean_boundary x hx⟩,fun x hx => ⟨h.probability_step x hx,h.mean_step x hx⟩⟩

/-- For a chain started outside F the first hit takes at least one step.
The joint identity is valid at every next state, and gives the literal
event-conditional probability on every nonnull next-state atom. -/
theorem absorption_first_step_conditional_probabilities (x : E) (hx : x ∉ F) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let H := {w : ℕ → E | sourcePathFirstHit F w < ⊤}
    let A := fun y => {w : ℕ → E | w 1 = y}
    (∀ w : ℕ → E, w 0 = x → 1 ≤ sourcePathFirstHit F w) ∧
      (∀ y, P (A y ∩ H) = K x y * sourceFirstHitProbability K hK F y) ∧
      (∀ y, K x y ≠ 0 → P[H | A y] = sourceFirstHitProbability K hK F y) ∧
      sourceFirstHitProbability K hK F x = ∑' y, P[H | A y] * K x y := by
  let P := (canonicalSourceLawFrom K hK x).measure
  let S := finiteSetCanonicalSourceProcess K hK x
  let H := {w : ℕ → E | sourcePathFirstHit F w < ⊤}
  let A := fun y => {w : ℕ → E | w 1 = y}
  let shift := fun (w : ℕ → E) (n : ℕ) => w (1+n)
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have h0 : ∀ᵐ w ∂P, w 0 = x := by
    rw [ae_iff]
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2
    change (canonicalSourceLawFrom K hK x).measure {w | w 0 = x} = 1
    simp [canonicalSourceLawFrom_marginal,countableKernelPower]
  have hshift : Measurable shift := Measurable.of_eval (fun n => measurable_pi_apply (1+n))
  have hH : MeasurableSet H := by
    rw [show H = everHitSet F from (everHitSet_eq_firstHit_finite F).symm,everHitSet_eq_iUnion]
    exact MeasurableSet.iUnion fun n => measurableSet_pathHitSet n (Set.to_countable F).measurableSet
  have hA (y : E) : MeasurableSet (A y) := (measurableSet_singleton y).preimage (measurable_pi_apply 1)
  have hmass (y : E) : P (A y) = K x y := by
    change (canonicalSourceLawFrom K hK x).measure {w | w 1 = y} = _
    rw [canonicalSourceLawFrom_marginal,countableKernelPower_one]
  have hshifted : H =ᵐ[P] shift ⁻¹' H := by
    filter_upwards [h0] with w hw
    change (w ∈ H) = (shift w ∈ H)
    rw [show H = everHitSet F from (everHitSet_eq_firstHit_finite F).symm]
    apply propext
    change (∃ n, w n ∈ F) ↔ ∃ n, w (1+n) ∈ F
    constructor
    · rintro ⟨n,hn⟩
      cases n with
      | zero => exact (hx (hw ▸ hn)).elim
      | succ n => exact ⟨n,by simpa [Nat.add_comm] using hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨1+n,hn⟩
  have hj (y : E) : P (A y ∩ H) = K x y * sourceFirstHitProbability K hK F y := by
    have h := congrArg (fun Q : Measure (ℕ → E) => Q H) (sourceDirichlet_firstStep_restricted_shift S y)
    change (P.restrict (A y)).map shift H =
      (P (A y) • homogeneousMarkovPathMeasure K hK y) H at h
    rw [Measure.map_apply hshift hH,Measure.restrict_apply (hshift hH),Measure.smul_apply,
      smul_eq_mul,hmass] at h
    rw [inter_comm,measure_congr (hshifted.inter (Filter.Eventually.of_forall fun _ => rfl))]
    exact h
  have hcond (y : E) (hp : K x y ≠ 0) : P[H | A y] = sourceFirstHitProbability K hK F y := by
    have htop : K x y ≠ ⊤ := by rw [← hmass]; exact measure_ne_top _ _
    rw [cond_apply (hA y),hj,hmass,← mul_assoc,ENNReal.inv_mul_cancel hp htop,one_mul]
  refine ⟨?_,hj,hcond,?_⟩
  · intro w hw
    rw [firstPassage_eq_outside w F (hw ▸ hx)]
    exact (firstPassage_order_and_infinity w F).1
  · rw [(absorption_full_source_theorem K hK F).probability_step x hx]
    apply tsum_congr
    intro y
    by_cases hp : K x y = 0
    · simp [hp]
    · rw [hcond y hp,mul_comm]

/-- The full vector y ↦ a_F(y) is a version of the conditional probability
of hitting F given the first state. Equality of measures verifies the
disintegration identity on every measurable set of first-state values. -/
theorem absorption_first_step_conditional_version (x : E) (hx : x ∉ F) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let H := {w : ℕ → E | sourcePathFirstHit F w < ⊤}
    (P.restrict H).map (fun w => w 1) =
      (P.map (fun w => w 1)).withDensity (sourceFirstHitProbability K hK F) := by
  dsimp only
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton y),
    Measure.restrict_apply ((measurableSet_singleton y).preimage (measurable_pi_apply 1)),
    withDensity_apply _ (measurableSet_singleton y),lintegral_singleton,
    Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton y)]
  change _ = sourceFirstHitProbability K hK F y * (canonicalSourceLawFrom K hK x).measure {w | w 1 = y}
  rw [canonicalSourceLawFrom_marginal,countableKernelPower_one,mul_comm]
  exact (absorption_first_step_conditional_probabilities K hK F x hx).2.1 y

omit [DecidableEq E] in
/-- Any competing nonnegative solution has the same unit boundary values
as the actual hitting probabilities. -/
theorem competing_hitting_solution_on_target (a : E → ℝ≥0∞) (ha : ∀ y ∈ F, a y = 1)
    (x : E) (hx : x ∈ F) :
    a x = sourceFirstHitProbability K hK F x ∧ sourceFirstHitProbability K hK F x = 1 := by
  have h := (absorption_full_source_theorem K hK F).probability_boundary x hx
  exact ⟨(ha x hx).trans h.symm,h⟩

end ProSto.Markov
