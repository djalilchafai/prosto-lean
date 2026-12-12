import ProSto.Markov.SourceReflectedWalkClassification
import ProSto.Markov.CvAperFullSourceTheorem

/-! The archived square-return criterion uses n-step return probabilities.
Repeating the one-step probability can predict recurrence of a transient product. -/
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem square_return_product_criterion (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1) (z : E) :
    sourceStateRecurrent (independentProductKernel K) (independentProductKernel_row_sum K hr) (z,z) ↔
      (∑' n, countableKernelPower K n z z ^ 2) = ⊤ := by
  rw [sourceStateRecurrent_iff_green]
  simp only [kernelGreenPotential,independentProductKernel_power,pow_two]

theorem square_return_literal_counterexample :
    ∃ (K : ℕ → ℕ → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1),
      (∀ x y, sourceKernelLeads K x y) ∧
      (∀ x, sourceKernelPeriod (fun a b => (K a b).toReal) x = 1) ∧
      (∑' _n : ℕ, K 0 0 ^ 2) = ⊤ ∧
      (∑' n, countableKernelPower K n 0 0 ^ 2) < ⊤ ∧
      sourceStateTransient (independentProductKernel K) (independentProductKernel_row_sum K hr) (0,0) := by
  let p : ℝ≥0 := 3/4
  let K := reflectedWalkKernel p
  have tt := reflected_walk_transition p (by norm_num [p]) (by norm_num [p])
  have loop : 0 < K 0 0 := by rw [show K 0 0 = _ from tt.2.2.1]; apply ENNReal.coe_pos.mpr; apply tsub_pos_of_lt; norm_num [p]
  have row := tt.1
  have kfin (a b : ℕ) : K a b ≠ ⊤ := ne_top_of_tsum_ne_top (by rw [show (∑' i, K a i)=1 from row a]; exact ENNReal.one_ne_top) b
  let Q := fun a b => (K a b).toReal
  have qr (a : ℕ) : ∑' b, Q a b = 1 := by
    change (∑' b, (K a b).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq (kfin a),show (∑' b, K a b)=1 from row a, ENNReal.toReal_one]
  have kn (a b : ℕ) : 0 ≤ Q a b := ENNReal.toReal_nonneg
  have eq : realKernelENN Q = K := by funext a b; exact ENNReal.ofReal_toReal (kfin a b)
  have ir : RealKernelIrreducible Q := by
    intro a b
    obtain ⟨n,hn,h⟩ := tt.2.2.2.2 a b
    exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos Q kn
      (realKernelPower_bounds_and_convolution_summable Q kn qr).2 n a b).mpr (eq.symm ▸ h)⟩
  have g := (sourceStateTransient_iff_green K row 0).1
    (reflected_walk_outward_transient p (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) 0)
  have sq : (∑' n, countableKernelPower K n 0 0 ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun n => ?_) g
    have le1 : countableKernelPower K n 0 0 ≤ 1 :=
      (le_tsum (f:=countableKernelPower K n 0) 0).trans_eq (sourceKernelPower_row_sum K row n 0)
    simpa only [pow_two,mul_one] using (mul_le_mul_right le1 (countableKernelPower K n 0 0))
  exact ⟨K,row,tt.2.2.2.2,sourceKernelPeriod_one_of_self_loop Q kn qr ir
    (x:=0) (ENNReal.toReal_pos loop.ne' (kfin 0 0)),
    ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero 2 loop.ne'),sq,
    (sourceStateTransient_iff_not_recurrent _ _ _).2 fun h =>
      sq.ne ((square_return_product_criterion K row 0).1 h)⟩

theorem square_return_coupling_merge (K : E → E → ℝ) (kn : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y,K x y = 1) (hi : RealKernelIrreducible K)
    (z : E) (aper : sourceKernelPeriod K z = 1)
    (sq : (∑' n, countableKernelPower (realKernelENN K) n z z ^ 2) = ⊤) :
    let Q := realKernelENN K
    let rows := sourcePeriodENN_rows K kn hr
    let prod := independentProductKernel Q
    let prodRows := independentProductKernel_row_sum Q rows
    (∀ a b, sourceKernelLeads prod a b) ∧ CanonicalKernelRecurrent prod prodRows ∧
    (∀ ν₁ ν₂ : Measure E, IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      Tendsto (fun n => ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure Q ν₁ n)
        (sourceKernelLawMeasure Q ν₂ n)) atTop (𝓝 0)) ∧
    ((∃ x, ¬ chapterPositiveRecurrent Q rows x) → ¬∃ μ : Measure E,
      IsProbabilityMeasure μ ∧ chapterInvariantMeasure Q μ) := by
  intro Q rows prod prodRows
  have ev := coupling_period_one_eventual_positive K kn hr hi z aper
  have ir := independentProductKernel_irreducible_of_eventualPositive Q ev
  have one := (square_return_product_criterion Q rows z).2 sq
  have recp : CanonicalKernelRecurrent prod prodRows := fun a =>
    (sourceStateRecurrent_iff_actual_return prod prodRows a).1
      (sourceStateRecurrent_of_leads prod prodRows one (ir (z,z) a))
  refine ⟨ir,recp,?_,?_⟩
  · intro ν₁ ν₂ h₁ h₂
    let S := sourceMarkovProcess_from_initial_kernel (fun x => ν₁ {x}) (probabilityMeasure_atom_sum ν₁ h₁) Q rows
    let R := sourceMarkovProcess_from_initial_kernel (fun x => ν₂ {x}) (probabilityMeasure_atom_sum ν₂ h₂) Q rows
    have hRS : R.transition = S.transition :=
      (show R.transition = Q from rfl).trans (show S.transition = Q from rfl).symm
    let Z := independentProductSourceProcess S R hRS
    let := S.probability
    let := R.probability
    have finite : ∀ᵐ ω ∂S.measure.prod R.measure, independentMeetingTime S R ω < ⊤ := by
      filter_upwards [coupling_sourceChain_hits_point_ae Z ir recp (z,z)] with ω hω
      obtain ⟨n,hn⟩ := hω
      rw [independentMeetingTime,lt_top_iff_ne_top,ne_eq,sourcePathFirstHit_eq_top_iff,not_not]
      exact ⟨n,show (Z.trajectory ω n).1=(Z.trajectory ω n).2 by rw [hn]⟩
    have ht := coupling_stoppingTime_survival_tendsto_zero _ (sourceMarkovProcessFiltration Z)
      (independentMeetingTime S R) (independentMeetingTime_isStoppingTime S R hRS) finite
    have le (n : ℕ) := independentMeeting_totalVariation_bound S R hRS n
    have hx (n : ℕ) := sourceMarkov_timeLaw_eq_kernelLawMeasure S ν₁ (fun _ => rfl) n
    have hy (n : ℕ) := sourceMarkov_timeLaw_eq_kernelLawMeasure R ν₂ (fun _ => rfl) n
    let _ (n : ℕ) : IsProbabilityMeasure (sourceKernelLawMeasure Q ν₁ n) := sourceKernelLawMeasure_probability Q rows ν₁ h₁ n
    let _ (n : ℕ) : IsProbabilityMeasure (sourceKernelLawMeasure Q ν₂ n) := sourceKernelLawMeasure_probability Q rows ν₂ h₂ n
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun n => by rw [ProSto.Appendices.sourceTotalVariation_attained]; exact abs_nonneg _
    · exact Eventually.of_forall fun n => by
        have e := le n; rw [hx,hy] at e; exact e
  · rintro ⟨x,hx⟩ ⟨μ,hμ,inv⟩
    have iq (a b : E) : sourceKernelLeads Q a b := by
      obtain ⟨n,hn,hp⟩ := hi a b
      exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K kn
        (realKernelPower_bounds_and_convolution_summable K kn hr).2 n a b).1 hp⟩
    have h := irreducible_invariantProbability_positiveRecurrent Q rows _ inv.2.2 (probabilityMeasure_atom_sum μ hμ) iq
    exact hx ⟨(sourceStateRecurrent_iff_actual_return Q rows x).2 (h.1 x),(h.2 x).1⟩

end ProSto.Markov
