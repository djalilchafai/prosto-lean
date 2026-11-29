import ProSto.Martingales.SourceNearestNeighborBlockEvents
import ProSto.Martingales.SourceGeometricExitMoments
import ProSto.Gaussian.RejectionSamplerBernoulliTrials

/-! The actual maximum-displacement block events, their first success, and
a positive exponential moment for interval exit with a random start. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_iid_interval_geometric_exit (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ℕ → Ω → ℤ) (hm : ∀ n, Measurable (M n)) (a b : ℤ) (hab : a<b)
    (h0 : ∀ᵐ ω ∂P, M 0 ω ∈ Icc a b)
    (hstep : ∀ n, ∀ᵐ ω ∂P, M (n+1) ω-M n ω ∈ ({-1,0,1}:Set ℤ))
    (hi : iIndepFun (fun n ω => M (n+1) ω-M n ω) P)
    (hid : ∀ n, IdentDistrib (fun ω => M (n+1) ω-M n ω) (fun ω => M 1 ω-M 0 ω) P P)
    (mean : (∫ ω, ((M 1 ω-M 0 ω:ℤ):ℝ) ∂P)=0)
    (var : Var[fun ω => ((M 1 ω-M 0 ω:ℤ):ℝ);P]=1)
    (N : ℕ) (hN : (b-a).toNat+1<N) :
    let T := hittingAfter M {a,b} 0
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let W := fun ω k (j : Fin N) => M (N*k+j.val+1) ω-M (N*k+j.val) ω
    let B := intervalBlockEvent N (b-a)
    let A := fun k => {ω | ∃ j : Fin N, b-a < |M (N*k+j.val) ω-M (N*k) ω|}
    let q := Gaussian.rejectionSamplerSuccessParameter
      (Measure.infinitePi fun _ : Fin N => bernoulliMeasure (1:ℤ) (-1) ⟨1/2,by norm_num⟩) B
    let J := fun ω => Gaussian.rejectionSamplerFirstTime B (W ω)
    let K := fun ω => Gaussian.rejectionSamplerIndex B (W ω)
    0<(q:ℝ) ∧ (q:ℝ)<1 ∧ iIndepSet A P ∧
    (∀ k, P.real (A k)=q) ∧ P (limsup A atTop)=1 ∧
    iIndepFun (fun k => (A k).indicator (fun _ => (1:ℝ))) P ∧
    (∀ k, HasLaw ((A k).indicator (fun _ => (1:ℝ))) (bernoulliMeasure 1 0 q) P) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂P, J ω=k ↔ ω∈A k ∧ ∀ i<k, ω∉A i) ∧
    HasLaw K (geometricMeasure q) P ∧
    (∀ᵐ ω ∂P, J ω=K ω ∧ T ω≤((N*K ω+(N-1):ℕ):WithTop ℕ) ∧
      T ω≤((N*(K ω+1):ℕ):WithTop ℕ) ∧ T ω≠⊤) ∧
    (∃ θ : ℝ, 0<θ ∧ Integrable (fun ω => Real.exp (θ*L ω)) P) ∧
    (∀ j : ℕ, Integrable (fun ω => (L ω)^j) P) ∧ Integrable L P := by
  classical
  intro T L W B A q J K
  let Z := fun n ω => M (n+1) ω-M n ω
  let ν := bernoulliMeasure (1:ℤ) (-1) (⟨1/2,by norm_num⟩ : unitInterval)
  let Q := Measure.infinitePi (fun _ : Fin N => ν)
  have hmZ (n) : Measurable (Z n) := (hm _).sub (hm n)
  have hl₀ : HasLaw (Z 0) ν P := (source_centered_nearest_neighbor_stake P (Z 0) (hmZ 0) (hstep 0) mean var).2.2
  have hl (n) : HasLaw (Z n) ν P := ⟨(hmZ n).aemeasurable,(hid n).map_eq.trans hl₀.map_eq⟩
  have hW : HasLaw W (Gaussian.rejectionSamplerIidLaw Q) P :=
    source_iid_block_law P ν Z hmZ hi hl N (by omega)
  have hw (k : ℕ) : HasLaw (fun ω => W ω k) Q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k).hasLaw.comp hW
  have wi : iIndepFun (fun k ω => W ω k) P := (iIndepFun_iff_hasLaw_Pi_infinitePi hw hW.aemeasurable).mpr hW
  have hB : MeasurableSet B := (Set.to_countable _).measurableSet
  have qual := interval_block_event_parameter N (b-a) (sub_pos.mpr hab) hN
  have pos : 0<Q B := qual.1
  have lt : Q B<1 := qual.2
  have qpos : 0<(q:ℝ) := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  have qlt : (q:ℝ)<1 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr lt |>.trans_eq (by simp)
  have hk : HasLaw K (geometricMeasure q) P := (Gaussian.rejectionSampler_index_geometric_hasLaw Q B hB pos.ne').comp hW
  have jf : ∀ᵐ ω ∂P, J ω<⊤ := (hW.ae_iff (p:=fun w => Gaussian.rejectionSamplerFirstTime B w<⊤)
    (by have hh := Gaussian.rejectionSampler_firstTime_measurable B hB; fun_prop)).mpr
      (Gaussian.rejectionSampler_termination_ae Q B hB pos.ne')
  have equiv (k : ℕ) : A k=(fun ω => W ω k) ⁻¹' B := by
    ext ω
    exact (source_interval_block_displacement M a b N ω k).symm
  have hmW (k : ℕ) : Measurable (fun ω => W ω k) := Measurable.of_eval (fun j => hmZ (N*k+j.val))
  have hmA k : MeasurableSet (A k) := equiv k ▸ hB.preimage (hmW k)
  have indep : iIndepSet A P := (iIndepSet_iff_meas_biInter hmA).mpr fun s => by
    simpa only [equiv] using wi.measure_inter_preimage_eq_mul s (sets:=fun _ => B) (fun _ _ => hB)
  have mass k : P (A k)=Q B := by
    rw [equiv,←Measure.map_apply_of_aemeasurable (hw k).aemeasurable hB,(hw k).map_eq]
  have bc := measure_limsup_eq_one hmA indep (by simp_rw [mass]; exact ENNReal.tsum_const_eq_top_of_ne_zero pos.ne')
  have coin (k : ℕ) : (A k).indicator (fun _ => (1:ℝ)) = fun ω => Gaussian.rejectionSamplerCoin B (W ω k) := by
    rw [equiv]; funext ω; by_cases h : W ω k∈B <;> simp [Gaussian.rejectionSamplerCoin,h]
  have lawcoin k : HasLaw ((A k).indicator (fun _ => (1:ℝ))) (bernoulliMeasure 1 0 q) P := by
    rw [coin]; exact (Gaussian.rejectionSampler_coin_hasLaw Q B hB).comp (hw k)
  have independentCoins := wi.comp (fun _ => Gaussian.rejectionSamplerCoin B)
    (fun _ => Gaussian.rejectionSampler_coin_measurable B hB)
  have first (ω : Ω) (k : ℕ) : J ω=k ↔ ω∈A k ∧ ∀ i<k, ω∉A i := by
    rw [show J ω=k ↔ _ from Gaussian.rejectionSampler_firstTime_eq_iff B (W ω) k]
    simp only [Gaussian.rejectionSamplerFirstEvent,mem_ofPred_eq,equiv,mem_preimage]
  have coupling : ∀ᵐ ω ∂P, J ω=K ω ∧ T ω≤((N*K ω+(N-1):ℕ):WithTop ℕ) ∧
      T ω≤((N*(K ω+1):ℕ):WithTop ℕ) ∧ T ω ≠ ⊤ := by
    filter_upwards [jf,h0,ae_all_iff.mpr hstep] with ω hfin hstart hsteps
    have ji := Gaussian.rejectionSampler_firstTime_eq_index B (W ω) hfin
    have hit := ((first ω _).mp ji).1
    rw [equiv] at hit
    have forced := (source_block_exit_forced M a b N ω hstart hsteps (K ω)).2 hit
    have weaker := forced.trans (WithTop.coe_le_coe.mpr (by rw [Nat.mul_add,Nat.mul_one]; omega :
      N*K ω+(N-1)≤N*(K ω+1)))
    exact ⟨ji,forced,weaker,ne_top_of_le_ne_top WithTop.coe_ne_top weaker⟩
  have mT : Measurable T := by
    let F := Filtration.natural M (fun n => (hm n).stronglyMeasurable)
    have stop : IsStoppingTime F T := (Filtration.stronglyAdapted_natural _).adapted.isStoppingTime_hittingAfter (by measurability)
    exact stop.measurable.mono stop.measurableSpace_le le_rfl
  have mL : Measurable L := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    ((measurable_of_countable (WithTop.untopD 0)).comp mT)
  have moments := source_geometric_clock_moments P L mL (fun _ => Nat.cast_nonneg _) K q qpos hk N (by omega) (by
    filter_upwards [coupling] with ω h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h.2.2.2
    change (t:WithTop ℕ)=T ω at ht
    have bound := h.2.2.1
    rw [←ht] at bound
    change (((T ω).untopD 0:ℕ):ℝ) ≤ _
    rw [←ht]; change (t:ℝ)≤_
    exact_mod_cast WithTop.coe_le_coe.mp bound)
  refine ⟨qpos,qlt,indep,fun k => congrArg ENNReal.toReal (mass k),bc,?_,lawcoin,fun k => ae_of_all _ (fun ω => first ω k),hk,coupling,moments⟩
  simpa only [coin,Function.comp_def] using independentCoins

end ProSto.Martingales
