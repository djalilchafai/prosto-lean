import ProSto.Markov.SourceErgodicSignedAverages
import ProSto.Markov.SourceInvariantClassReturnCoordinates

/-! The normalization, reward squeeze and return-block strong law on the
point-start trajectory law used in the ergodic theorem proof. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
variable (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1) (x : E)

theorem ergodic_invariant_normalization (hi : ∀ a b, sourceKernelLeads K a b)
    (hrec : ∀ y, sourceStateRecurrent K hr y) :
    let ν := returnOccupationMeasure K hr x
    chapterInvariantMeasure K ν ∧ ν {x} = 1 ∧
      ∀ μ : Measure E, chapterInvariantMeasure K μ → μ = μ {x} • ν := by
  intro ν
  have hc : sourceCommunicationClass K x=univ := eq_univ_of_forall fun y => Or.inr ⟨hi x y,hi y x⟩
  have hC : sourceIsRecurrenceClass K hr univ := ⟨⟨x,hc⟩,fun y _ => hrec y⟩
  obtain ⟨hν,_,hx,_,_,hμ⟩ := recurrent_class_canonical_invariant_measure K hr univ hC x (mem_univ x)
  exact ⟨hν,hx,fun μ hm => hμ μ hm (by simp)⟩

theorem ergodic_nonnegative_excursion_rewards (hrec : sourceStateRecurrent K hr x)
    (f : E → ℝ) (hf : ∀ z, 0 ≤ f z) (hInt : Integrable f (returnOccupationMeasure K hr x)) :
    let P := (canonicalSourceLawFrom K hr x).measure
    let Z := singletonExcursionReward x f
    let ν := returnOccupationMeasure K hr x
    iIndepFun Z P ∧ (∀ j, IdentDistrib (Z j) (Z 0) P P) ∧
      (∫ w, Z 0 w ∂P) = ∫ w, pathRewardSum f (singletonReturnNat x 1 w) w ∂P ∧
      (∫ w, Z 0 w ∂P) = ∫ z, f z ∂ν ∧
      ∀ᵐ w ∂P, let T := fun k => singletonReturnNat x k w
        let N := singletonVisitCount x w
        (∀ n, pathRewardSum (fun z => if z=x then 1 else 0) n w = (N n : ℝ)) ∧
        (∀ m, pathRewardSum f (T m) w = ∑ j ∈ Finset.range m, Z j w) ∧
        (∀ n, 0<n → pathRewardSum f (T (N n-1)) w/(N n : ℝ) ≤ pathRewardSum f n w/(N n : ℝ) ∧
          pathRewardSum f n w/(N n : ℝ) ≤ pathRewardSum f (T (N n)) w/(N n : ℝ)) ∧
        Tendsto N atTop atTop ∧
        Tendsto (fun m => pathRewardSum f (T m) w/(m:ℝ)) atTop (𝓝 (∫ z, f z ∂ν)) ∧
        Tendsto (fun n => pathRewardSum f n w/(N n:ℝ)) atTop (𝓝 (∫ z, f z ∂ν)) := by
  intro P Z ν
  have hper := canonical_nonnegative_reward_per_visit_strongLaw K hr x hrec f hf hInt
  have hepoch := canonical_nonnegative_reward_epoch_strongLaw K hr x hrec f hf hInt
  have hgood := canonical_recurrent_successiveSingletonReturns_finite_ae K hr x hrec
  have hsum : ∀ᵐ w ∂P, ∀ m, pathRewardSum f (singletonReturnNat x m w) w =
      ∑ j ∈ Finset.range m,Z j w := by
    filter_upwards [hgood] with w hw m
    obtain ⟨t,ht,_⟩ := hw m
    rw [show (∑ j ∈ Finset.range m,Z j w)=_ from singletonExcursionReward_sum x f w m,
      singletonStoppedReward_of_some x f m t w ht,singletonReturnNat_of_some x m t w ht]
  refine ⟨singletonExcursionReward_iIndepFun K hr x hrec f,singletonExcursionReward_identDistrib K hr x hrec f,
    integral_congr_ae (hsum.mono fun w h => by simpa using (h 1).symm),
    singletonExcursionReward_zero_integral_nonneg K hr x hrec f hf hInt,?_⟩
  filter_upwards [hgood,hsum,hepoch,hper] with w hw hs he hp
  have h0 : w 0 = x := by
    obtain ⟨a,ha,hax⟩ := hw 0
    simpa using (show a=0 from Option.some.inj (ha.symm.trans (actualSuccessiveSetReturn_zero {x} w))) ▸ hax
  have finite : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k w = some t := fun k => ⟨(hw k).choose,(hw k).choose_spec.1⟩
  refine ⟨fun n => ?_,hs,fun n hn => ?_,singletonVisitCount_tendsto_atTop x w h0 finite,he,hp⟩
  · simp [pathRewardSum,singletonVisitCount,Nat.cast_ite]
  · have hb := singletonVisitCount_actualReturn_bounds x w h0 finite n hn
    exact ⟨div_le_div_of_nonneg_right (pathRewardSum_monotone f hf w hb.1.le) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right (pathRewardSum_monotone f hf w hb.2) (Nat.cast_nonneg _)⟩

end ProSto.Markov
