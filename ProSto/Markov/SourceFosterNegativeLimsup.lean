import ProSto.Markov.FosterNonnegativeCriterion
import ProSto.Markov.SourceMarkovActualEdgeSupport
import ProSto.Markov.SourceMarkovUnboundedConditionalMean
import ProSto.Markov.SourceReflectedWalkInvariantLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.Data.EReal.Operations

/-! Foster's negative-limsup example with the original transition-row means.
The drift limsup uses the extended reals and can equal negative infinity. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

noncomputable section
namespace ProSto.Markov

def naturalWalkRowMean (K : ℕ → ℕ → ℝ≥0∞) (x : ℕ) : ℝ≥0∞ :=
  ∑' y, K x y * (y : ℝ≥0∞)

def naturalWalkRowDrift (K : ℕ → ℕ → ℝ≥0∞) (x : ℕ) : ℝ :=
  (naturalWalkRowMean K x).toReal - x

/-- The ordinary event-conditioned next-state mean and signed mean increment
on the given space, for each state actually occupied at the specified time. -/
theorem natural_walk_conditional_row_means {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω ℕ) (n x : ℕ)
    (hx : S.measure {w | S.trajectory w n = x} ≠ 0)
    (hm : naturalWalkRowMean S.transition x < ⊤) :
    let P := S.measure[|{w | S.trajectory w n = x}]
    let X := S.trajectory
    P.map (fun w => X w (n+1)) = transitionRowMeasure S.transition x ∧
    (∫⁻ w, (X w (n+1) : ℝ≥0∞) ∂P) = naturalWalkRowMean S.transition x ∧
    Integrable (fun w => (X w (n+1) : ℝ)) P ∧
    (∫ w, ((X w (n+1) : ℝ) - X w n) ∂P) = naturalWalkRowDrift S.transition x := by
  intro P X
  let := S.probability
  have hnow : MeasurableSet {w | X w n = x} :=
    (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S n)
  have hnext := sourceMarkovProcess_coordinate_measurable S (n+1)
  let _ : IsProbabilityMeasure P := cond_isProbabilityMeasure hx
  have hlaw : P.map (fun w => X w (n+1)) = transitionRowMeasure S.transition x := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply hnext (measurableSet_singleton y), source_transitionRowMeasure_singleton]
    rw [ProbabilityTheory.cond_apply' ((measurableSet_singleton y).preimage hnext)]
    change (S.measure {w | S.trajectory w n = x})⁻¹ *
      S.measure {w | S.trajectory w n = x ∧ S.trajectory w (n+1) = y} = S.transition x y
    rw [sourceMarkovProcess_adjacent_joint, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hx (measure_ne_top _ _),mul_one]
  have hlin : (∫⁻ w, (X w (n+1) : ℝ≥0∞) ∂P) = naturalWalkRowMean S.transition x := by
    rw [← lintegral_map (measurable_of_countable (fun y : ℕ => (y : ℝ≥0∞))) hnext, hlaw]
    simp [naturalWalkRowMean,transitionRowMeasure,lintegral_sum_measure]
  have hint : Integrable (fun w => (X w (n+1) : ℝ)) P := by
    refine ⟨((measurable_of_countable (fun y : ℕ => (y : ℝ))).comp hnext).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all P (fun w => Nat.cast_nonneg _))).mpr
    simpa [hlin] using hlin.trans_lt hm
  refine ⟨hlaw,hlin,hint,?_⟩
  have heq : (fun w => (X w (n+1) : ℝ) - X w n) =ᵐ[P] (fun w => (X w (n+1) : ℝ) - x) := by
    filter_upwards [ae_cond_mem (μ := S.measure) hnow] with w hw
    exact congrArg (fun a : ℕ => (X w (n+1) : ℝ) - a) hw
  rw [integral_congr_ae heq, integral_sub hint (integrable_const _), integral_const]
  have hreal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P (fun w => Nat.cast_nonneg (X w (n+1))))
  simp only [ENNReal.ofReal_natCast, hlin] at hreal
  have hpos : 0 ≤ ∫ w, (X w (n+1) : ℝ) ∂P := integral_nonneg (fun _ => Nat.cast_nonneg _)
  simp [naturalWalkRowDrift,← hreal,ENNReal.toReal_ofReal hpos]

/-- The cutoff and the permitted values of epsilon in both extended-limsup cases. -/
theorem foster_negative_limsup_nat_chain (K : ℕ → ℕ → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (hirr : ∀ a b, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n a b)
    (hfinite : ∀ x, naturalWalkRowMean K x < ⊤)
    (hneg : Filter.limsup (fun x => (naturalWalkRowDrift K x : EReal)) atTop < 0) :
    let d := Filter.limsup (fun x => (naturalWalkRowDrift K x : EReal)) atTop
    let cutoff := fun ε : ℝ => ∃ x₀ : ℕ, (Iic x₀).Finite ∧ (Iic x₀).Nonempty ∧
      ∀ x, x₀ < x → naturalWalkRowDrift K x ≤ -ε ∧
        ENNReal.ofReal ε + naturalWalkRowMean K x ≤ (x : ℝ≥0∞)
    (∀ r : ℝ, d = r → ∀ ε : ℝ, 0 < ε → ε < -r → cutoff ε) ∧
    (d = ⊥ → cutoff 1) ∧ CanonicalKernelRecurrent K hK ∧
    (∀ x, canonicalMeanReturnTime K hK x < ⊤) := by
  intro d cutoff
  have hc (ε : ℝ) (hε : 0 < ε) (hd : d < ((-ε : ℝ) : EReal)) : cutoff ε := by
    have hev : ∀ᶠ x : ℕ in atTop, (naturalWalkRowDrift K x : EReal) < ((-ε : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt hd
    obtain ⟨N,hN⟩ := eventually_atTop.1 hev
    refine ⟨N,finite_Iic N,⟨0,Nat.zero_le _⟩,?_⟩
    intro x hx
    have h := (EReal.coe_lt_coe_iff.mp (hN x hx.le)).le
    refine ⟨h,?_⟩
    change (naturalWalkRowMean K x).toReal - x ≤ -ε at h
    have hlt : ε + (naturalWalkRowMean K x).toReal ≤ x := by linarith
    simpa [ENNReal.ofReal_add hε.le ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinite x).ne]
      using ENNReal.ofReal_le_ofReal hlt
  have hf (r : ℝ) (hr : d = r) (ε : ℝ) (hε : 0 < ε) (hlt : ε < -r) : cutoff ε :=
    hc ε hε (hr ▸ EReal.coe_lt_coe_iff.mpr (by linarith))
  have hb (hd : d = ⊥) : cutoff 1 := hc 1 zero_lt_one (hd ▸ EReal.bot_lt_coe _)
  have hex : ∃ ε : ℝ, 0 < ε ∧ cutoff ε := by
    change d < 0 at hneg
    cases hd : d using EReal.rec with
    | bot => exact ⟨1,zero_lt_one,hb hd⟩
    | coe r =>
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp (hd ▸ hneg)
      exact ⟨-r/2, by linarith, hf r hd _ (by linarith) (by linarith)⟩
    | top => simp [hd] at hneg
  obtain ⟨ε,hε,N,hN,hnon,hcut⟩ := hex
  refine ⟨hf,hb,foster_nonnegative_source_theorem K hK hirr (Iic N) hN hnon
    (fun x => (x : ℝ≥0)) ε hε (fun x _ => ?_) (fun x hx => ?_)⟩
  · simpa [naturalWalkRowMean] using hfinite x
  · simpa [naturalWalkRowMean] using (hcut x (lt_of_not_ge hx)).2

/-- A true bit adds one arrival; a false bit serves one customer if present.
The departure from an empty queue leaves its size at zero. -/
def singleServerQueueNext (x : ℕ) (arrival : Bool) : ℕ :=
  if arrival then x+1 else x-1

/-- The reflected queue has the stated birth and death transitions, and it
satisfies the negative-limsup hypothesis exactly for an inward bias. -/
theorem reflected_queue_drift_limsup (p : ℝ≥0) (hp : 0 < p) (h1 : p < 1) :
    let K := reflectedWalkKernel p
    let input : Measure Bool := (p : ℝ≥0∞) • Measure.dirac true + ((1-p : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
    IsProbabilityMeasure input ∧
    (∀ x, input.map (singleServerQueueNext x) = transitionRowMeasure K x) ∧
    (∀ x, K x (x+1) = p ∧ K (x+1) x = ((1-p : ℝ≥0) : ℝ≥0∞)) ∧ K 0 0 = ((1-p : ℝ≥0) : ℝ≥0∞) ∧
    (∀ x, naturalWalkRowMean K x < ⊤) ∧ naturalWalkRowDrift K 0 = p ∧
    (∀ x, 0 < x → naturalWalkRowDrift K x = 2*(p : ℝ)-1) ∧
    Filter.limsup (fun x => (naturalWalkRowDrift K x : EReal)) atTop = ((2*(p : ℝ)-1 : ℝ) : EReal) ∧
    (Filter.limsup (fun x => (naturalWalkRowDrift K x : EReal)) atTop < 0 ↔ (p : ℝ) < 1/2) := by
  intro K input
  have ht := reflected_walk_transition p hp h1
  have mass : (p : ℝ≥0∞) + ((1-p : ℝ≥0) : ℝ≥0∞) = 1 := by exact_mod_cast add_tsub_cancel_of_le h1.le
  have row (x) : naturalWalkRowMean K x = (p : ℝ≥0∞) * (x+1 : ℕ) +
      ((1-p : ℝ≥0) : ℝ≥0∞) * (x-1 : ℕ) := by
    cases x <;> simp [naturalWalkRowMean,K,reflectedWalkKernel,add_mul,ite_mul,ENNReal.tsum_add]
  have hpq : ((1-p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := by rw [NNReal.coe_sub h1.le]; rfl
  have htail (x : ℕ) (hx : 0 < x) : naturalWalkRowDrift K x = 2*(p : ℝ)-1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    rw [naturalWalkRowDrift,row,ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul,Nat.succ_sub_one]
    change (p : ℝ) * (((n+1+1 : ℕ) : ℝ≥0∞).toReal) + (((1-p : ℝ≥0) : ℝ) * (n : ℝ)) - (n+1 : ℕ) = _
    rw [ENNReal.toReal_natCast,hpq]
    push_cast
    ring
  have hlim : Filter.limsup (fun x => (naturalWalkRowDrift K x : EReal)) atTop =
      ((2*(p : ℝ)-1 : ℝ) : EReal) := by
    rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) ((2*(p : ℝ)-1 : ℝ) : EReal)]
    exact Filter.limsup_congr ((eventually_gt_atTop 0).mono fun x hx => congrArg Real.toEReal (htail x hx))
  refine ⟨⟨by simpa [input] using mass⟩, ?_, ht.2.1, ht.2.2.1, ?_, ?_, htail, hlim, ?_⟩
  · intro x
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      source_transitionRowMeasure_singleton]
    cases x <;> simp [input,singleServerQueueNext,K,reflectedWalkKernel,Measure.add_apply,
      smul_eq_mul,Set.indicator,eq_comm]
  · intro x
    rw [row]
    finiteness
  · simp [naturalWalkRowDrift,row]
  · rw [hlim]
    change ((2*(p : ℝ)-1 : ℝ) : EReal) < ((0 : ℝ) : EReal) ↔ _
    rw [EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

end ProSto.Markov
