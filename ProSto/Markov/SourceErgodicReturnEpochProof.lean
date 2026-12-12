import ProSto.Markov.SourceRecurrentExcursionRenewal
import ProSto.Markov.RecurrentStateOccupationFrequency

/-! Return epoch inversion and the two averages in the recurrent frequency proof. -/
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The first positive return, adjacent strict/inclusive bounds and the
fractional bounds for every time at which both denominators are positive. -/
theorem ergodic_actual_return_epoch_bounds (S : SourceMarkovProcess Ω E) (x : E)
    (hs : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    ∀ᵐ ω ∂S.measure, let w := S.trajectory ω
      let T := fun k => singletonReturnNat x k w
      let N := singletonVisitCount x w
      T 0 = 0 ∧ actualFirstReturn x w = some (T 1) ∧ StrictMono T ∧
        Tendsto T atTop atTop ∧ Tendsto N atTop atTop ∧
        (∀ n, 0 < n → T (N n-1) < n ∧ n ≤ T (N n)) ∧
        ∀ n, 2 ≤ N n →
          ((N n-1 : ℕ) : ℝ)/N n * ((T (N n-1) : ℝ)/(N n-1 : ℕ)) ≤ (n : ℝ)/N n ∧
            (n : ℝ)/N n ≤ (T (N n) : ℝ)/N n := by
  filter_upwards [recurrent_excursion_epochs S x hs hr] with ω he
  let w := S.trajectory ω
  let T := fun k => singletonReturnNat x k w
  let N := singletonVisitCount x w
  have hf : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k w = some t :=
    fun k => ⟨_,(he.2.2 k).1⟩
  have hz : w 0 = x := by simpa [he.1] using (he.2.2 0).2.1.2.1
  have hfirst := actualSuccessiveSetReturn_step ({x} : Set E) 0 0 w (actualSuccessiveSetReturn_zero {x} w)
  have h1 : actualFirstReturn x w = some (T 1) := by
    simpa [actualFirstPositiveSetHit_singleton] using hfirst.symm.trans (he.2.2 1).1
  have hb := singletonVisitCount_actualReturn_bounds x w hz hf
  refine ⟨he.1,h1,he.2.1,he.2.1.tendsto_atTop,singletonVisitCount_tendsto_atTop x w hz hf,hb,?_⟩
  intro n hn
  change 2 ≤ N n at hn
  have hn0 : 0 < n := by
    by_contra! h
    have heq : n = 0 := by omega
    simp [heq,N,singletonVisitCount] at hn
  have h := hb n hn0
  have hp : ((N n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N n-1 ≠ 0 by omega)
  have eqn : ((N n-1 : ℕ) : ℝ)/N n * ((T (N n-1) : ℝ)/(N n-1 : ℕ)) =
      (T (N n-1) : ℝ)/N n := by field_simp
  exact ⟨eqn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast h.1.le) (Nat.cast_nonneg _)),
    div_le_div_of_nonneg_right (by exact_mod_cast h.2) (Nat.cast_nonneg _)⟩

/-- The joint law of actual differences is a product of the first positive return law,
and their sum is the corresponding actual epoch. -/
theorem ergodic_return_gap_product_and_sum (S : SourceMarkovProcess Ω E) (x : E)
    (hs : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let D := fun k ω => singletonReturnGap x k (S.trajectory ω)
    S.measure.map (fun ω k => D k ω) =
      Measure.infinitePi (fun _ : ℕ => S.measure.map (fun ω => (actualFirstReturn x (S.trajectory ω)).getD 0)) ∧
    ∀ᵐ ω ∂S.measure, ∀ n, singletonReturnNat x n (S.trajectory ω) =
      ∑ j ∈ Finset.range n, D j ω := by
  intro D
  have hsame : S.measure.map (D 0) =
      S.measure.map (fun ω => (actualFirstReturn x (S.trajectory ω)).getD 0) := by
    apply Measure.map_congr
    filter_upwards [ergodic_actual_return_epoch_bounds S x hs hr] with ω h
    simp [h.2.1,D,singletonReturnGap]
  refine ⟨(recurrent_return_renewal S x hs hr).2.1.trans (by rw [hsame]),?_⟩
  filter_upwards [recurrent_excursion_epochs S x hs hr] with ω h n
  exact (h.2.2 n).2.2.2

/-- Both epoch/return-index and time/visit-count converge to the same mean.
Infinite mean is expressed as divergence to positive infinity. -/
theorem ergodic_epoch_and_inverse_count_limits (S : SourceMarkovProcess Ω E) (x : E)
    (hs : S.initialLaw = constructCmPointInitialLaw x)
    (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    let m := canonicalMeanReturnTime S.transition S.transition_row_sum x
    let L := if m = ⊤ then atTop else 𝓝 m.toReal
    ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => (singletonReturnNat x n (S.trajectory ω) : ℝ)/n) atTop L ∧
      Tendsto (fun n : ℕ => (n : ℝ)/singletonVisitCount x (S.trajectory ω) n) atTop L := by
  intro m L
  have hmap := sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
    (by rw [hs]; funext y; by_cases h : y=x <;> simp [constructCmPointInitialLaw,h]) rfl
  have hT : ∀ᵐ ω ∂S.measure, Tendsto
      (fun n => (singletonReturnNat x n (S.trajectory ω) : ℝ)/n) atTop L := by
    apply ae_of_ae_map S.measurable_trajectory.aemeasurable (p := fun w =>
      Tendsto (fun n => (singletonReturnNat x n w : ℝ)/n) atTop L)
    rw [hmap]
    by_cases hm : m = ⊤
    · simpa [L,hm] using canonical_recurrent_returnEpoch_strongLaw_infiniteMean _ _ x hr hm
    · simpa [L,hm] using canonical_recurrent_returnEpoch_strongLaw_finiteMean _ _ x hr (lt_top_iff_ne_top.mpr hm)
  filter_upwards [hT,ergodic_actual_return_epoch_bounds S x hs hr] with ω hT hb
  let N := singletonVisitCount x (S.trajectory ω)
  let T := fun n => singletonReturnNat x n (S.trajectory ω)
  have hN : Tendsto N atTop atTop := hb.2.2.2.2.1
  have hbounds := hb.2.2.2.2.2.2
  have hprev := (tendsto_sub_atTop_nat 1).comp hN
  have hlow : ∀ᶠ n in atTop,
      ((T (N n-1) : ℝ)/(N n-1 : ℕ)) * (((N n-1 : ℕ) : ℝ)/N n) ≤ (n : ℝ)/N n := by
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    simpa only [mul_comm] using (hbounds n hn).1
  refine ⟨hT,?_⟩
  change Tendsto (fun n => (T n : ℝ)/n) atTop L at hT
  by_cases hm : m = ⊤
  · simp only [L,hm,ite_true] at hT ⊢
    exact tendsto_atTop_mono' atTop hlow
      ((hT.comp hprev).atTop_mul_pos (show (0 : ℝ) < 1 by norm_num) (returnCount_predecessor_ratio N hN))
  · simp only [L,ite_eq_right hm] at hT ⊢
    have hl := (hT.comp hprev).mul (returnCount_predecessor_ratio N hN)
    rw [mul_one] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (hT.comp hN) hlow ?_
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    exact (hbounds n hn).2

end ProSto.Markov
