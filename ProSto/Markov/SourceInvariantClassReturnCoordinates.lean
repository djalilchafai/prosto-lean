import ProSto.Markov.SourceClosedClassPositiveRecurrence

/-! Recovering return occupation and inverse mean return time from
the invariant equation on a single recurrent class, French lines 1966–1970. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem recurrent_class_measure_return_coordinates (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (C : Set E) (hC : sourceIsRecurrenceClass K hr C) (x : E) (hx : x∈C)
    (μ : Measure E) (hm : chapterInvariantMeasure K μ) (hs : μ Cᶜ=0) :
    let R := canonicalReturnOccupationWeight K hr x
    let T := canonicalMeanReturnTime K hr x
    0<μ {x} ∧ InvariantENNWeight K R ∧
      (∀ y, μ {y}=μ {x}*R y) ∧ μ univ=μ {x}*T ∧
      (∀ y, R y=μ {y}/μ {x}) ∧ T⁻¹=μ {x}/μ univ := by
  intro R T
  have outside (y : E) (hy : y∉C) : μ {y}=0 :=
    measure_mono_null (singleton_subset_iff.mpr hy) hs
  have comm (u : E) (hu : u∈C) (v : E) (hv : v∈C) : sourceKernelCommunicates K u v := by
    obtain ⟨z,hz⟩ := hC.1
    rw [←hz] at hu hv
    exact sourceKernelCommunicates_trans _ (sourceKernelCommunicates_symm _ hu) hv
  have leads (u : E) (hu : u∈C) (v : E) (hv : v∈C) (hne : u≠v) :
      sourceKernelLeads K u v := ((comm u hu v hv).resolve_left hne).1
  obtain ⟨z,hz⟩ := sourceMeasure_has_positive_atom μ hm.1
  have hzC : z∈C := by by_contra hn; exact hz.ne' (outside z hn)
  have hp : 0<μ {x} := by
    by_cases he : z=x
    · simpa [←he] using hz
    · obtain ⟨n,_,hk⟩ := leads z hzC x hx he
      exact (ENNReal.mul_pos hz.ne' hk.ne').trans_le
        (subinvariantWeight_mul_kernelPower_le K _ (fun i => (hm.2.2 i).le) n z x)
  have hf := hm.2.1 x
  let w := fun y => μ {y}/μ {x}
  have hw := invariantENNWeight_normalize K _ hm.2.2 x hp.ne' hf
  have hR : InvariantENNWeight K R := sourceChain_meanVisits_invariant_of_recurrent
    (canonicalSourceLawFrom K hr x) x (canonicalSourceLawFrom_initial_self K hr x)
    ((sourceStateRecurrent_iff_actual_return K hr x).mp (hC.2 x hx))
  have le (y : E) : R y ≤ w y :=
    canonicalReturnOccupation_le_normalized_invariant K hr x w hw.1 hw.2 y
  have hd := invariantENNWeight_residual K w R hw.1 hR le (fun y =>
    ne_top_of_le_ne_top (ENNReal.div_ne_top (hm.2.1 y) hp.ne') (le y))
  have rx : R x=1 := sourceChain_meanVisits_self _ x (canonicalSourceLawFrom_initial_self K hr x)
  have dx : w x-R x=0 := by rw [rx,show w x=1 from hw.2,tsub_self]
  have eqw (y : E) : R y=w y := by
    apply le_antisymm (le y)
    by_cases hy : y∈C
    · by_cases he : y=x
      · subst y; exact tsub_eq_zero_iff_le.mp dx
      · obtain ⟨n,_,hk⟩ := leads y hy x hx he
        have h := subinvariantWeight_mul_kernelPower_le K _ (fun i => (hd i).le) n y x
        change (w y-R y)*countableKernelPower K n y x ≤ w x-R x at h
        rw [dx,nonpos_iff_eq_zero,mul_eq_zero] at h
        exact tsub_eq_zero_iff_le.mp (h.resolve_right hk.ne')
    · simp [w,outside y hy]
  have atom (y : E) : μ {y}=μ {x}*R y := by
    rw [eqw]; exact (ENNReal.mul_div_cancel hp.ne' hf).symm
  have total : μ univ=μ {x}*T := by
    have e := congrArg (fun ν : Measure E => ν univ) (Measure.sum_smul_dirac μ)
    rw [Measure.sum_apply _ MeasurableSet.univ] at e
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at e
    rw [←e,show T=∑' y,R y from canonicalMeanReturnTime_eq_tsum K hr x,←ENNReal.tsum_mul_left]
    exact tsum_congr atom
  refine ⟨hp,hR,atom,total,eqw,?_⟩
  by_cases hi : T=⊤
  · simp [total,hi,ENNReal.mul_top hp.ne']
  · rw [total,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hp.ne') (Or.inl hf),←mul_assoc,ENNReal.mul_inv_cancel hp.ne' hf,one_mul]

theorem recurrent_class_canonical_invariant_measure (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (C : Set E) (hC : sourceIsRecurrenceClass K hr C) (x : E) (hx : x∈C) :
    let ν := returnOccupationMeasure K hr x
    chapterInvariantMeasure K ν ∧ ν Cᶜ=0 ∧ ν {x}=1 ∧
      ν univ=canonicalMeanReturnTime K hr x ∧
      (∀ y, ν {y}=canonicalReturnOccupationWeight K hr x y) ∧
      ∀ μ : Measure E, chapterInvariantMeasure K μ → μ Cᶜ=0 → μ=μ {x} • ν := by
  intro ν
  let R := canonicalReturnOccupationWeight K hr x
  have atom (y : E) : ν {y}=R y := Measure.sum_smul_dirac_singleton
  have rx : R x=1 := sourceChain_meanVisits_self _ x (canonicalSourceLawFrom_initial_self K hr x)
  have inv : InvariantENNWeight K R := sourceChain_meanVisits_invariant_of_recurrent
    (canonicalSourceLawFrom K hr x) x (canonicalSourceLawFrom_initial_self K hr x)
    ((sourceStateRecurrent_iff_actual_return K hr x).mp (hC.2 x hx))
  have closed := (closedSet_iff_no_exit_edge K hr C).mp ((source_recurrenceClass_criterion_and_closed K hr C).2 hC)
  have outside (y : E) (hy : y∉C) : R y=0 := by
    rw [show R y=∑' n,actualReturnKilledMarginal K hr x n y from meanVisits_eq_tsum_actualReturnKilledMarginal _ _ _ _]
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    apply measure_mono_null (s:=visitBeforeReturnEvent (fun n (ω : ℕ → E) => ω n) (actualFirstReturn x) n y)
      (t:={ω : ℕ → E | ω n=y}) (fun _ h => h.2)
    exact (canonicalSourceLawFrom_marginal K hr x n y).trans (sourceKernel_power_zero_outside K C closed x hx n y hy)
  have fin (y : E) : R y≠⊤ := by
    by_cases hy : y∈C
    · by_cases he : y=x
      · simp [he,rx]
      · obtain ⟨z,hz⟩ := hC.1
        rw [←hz] at hx hy
        have comm := sourceKernelCommunicates_trans K (sourceKernelCommunicates_symm K hy) hx
        obtain ⟨n,_,hp⟩ := ((comm.resolve_left he).1)
        have hh := subinvariantWeight_mul_kernelPower_le K R (fun u => (inv u).le) n y x
        intro htop
        simpa [htop,ENNReal.top_mul hp.ne',rx] using hh
    · simp [outside y hy]
  have nux := (atom x).trans rx
  refine ⟨⟨?_,fun y => (atom y).trans_ne (fin y),fun y => ?_⟩,?_,nux,?_,atom,fun μ hm hs => ?_⟩
  · intro hz; simp [hz] at nux
  · simpa only [atom] using inv y
  · change (Measure.sum _) Cᶜ=0
    rw [Measure.sum_apply _ (Set.to_countable _).measurableSet,ENNReal.tsum_eq_zero]
    intro y
    by_cases hy : y∈C <;> simp [Measure.smul_apply,Measure.dirac_apply,hy,show canonicalReturnOccupationWeight K hr x y=R y from rfl,outside]
  · change (Measure.sum _) univ=_
    rw [Measure.sum_apply _ MeasurableSet.univ,canonicalMeanReturnTime_eq_tsum]
    simp
  · have he := (recurrent_class_measure_return_coordinates K hr C hC x hx μ hm hs).2.2.1
    apply Measure.ext_of_singleton
    intro y
    exact (he y).trans (congrArg (μ {x} * ·) (atom y).symm)

end ProSto.Markov
