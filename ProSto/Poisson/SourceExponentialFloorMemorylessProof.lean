import ProSto.Poisson.SourceExponentialWaitingTimeMemorylessness
import ProSto.Poisson.SourceGeometricExponentialDisplays

/-! The memoryless route to discretization of an exponential variable.
At every integer floor the conditional remainder law is the same unit-cell law. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

private theorem independent_of_constant_floor_condition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℤ) (D : Ω → ℝ) (mf : Measurable F) (md : Measurable D)
    (Q : Measure ℝ) (hc : ∀ z : ℤ, P {ω | F ω=z} ≠ 0 →
      (P[|{ω | F ω=z}]).map D = Q) : IndepFun F D P := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have hmeas : (P.restrict (D ⁻¹' B)).map F = Q B • P.map F := by
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.map_apply mf (measurableSet_singleton _),Measure.restrict_apply ((measurableSet_singleton _).preimage mf),
      Measure.smul_apply,Measure.map_apply mf (measurableSet_singleton _),smul_eq_mul]
    by_cases hz : P {ω | F ω=z}=0
    · have h0 : P (F ⁻¹' {z})=0 := hz
      rw [h0,mul_zero]
      exact measure_mono_null inter_subset_left h0
    · have h := congrArg (fun μ : Measure ℝ => μ B) (hc z hz)
      rw [Measure.map_apply md hB,cond_apply' (hB.preimage md)] at h
      change P ({ω | F ω=z} ∩ D ⁻¹' B) = Q B * P {ω | F ω=z}
      rw [← h,mul_right_comm,ENNReal.inv_mul_cancel hz (measure_ne_top _ _),one_mul]
  have all (U : Set ℤ) (hU : MeasurableSet U) :
      P (F ⁻¹' U ∩ D ⁻¹' B) = Q B * P (F ⁻¹' U) := by
    have h := congrArg (fun μ : Measure ℤ => μ U) hmeas
    simpa only [Measure.map_apply mf hU,Measure.restrict_apply (hU.preimage mf),
      Measure.smul_apply,smul_eq_mul] using h
  have hQ : P (D ⁻¹' B) = Q B := by simpa using all univ MeasurableSet.univ
  rw [hQ,mul_comm,all A hA]

theorem geoexp_floor_memoryless_proof {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hm : Measurable Y)
    (rate : ℝ) (hr : 0<rate) (hl : P.map Y = expMeasure rate) :
    let F := fun ω => Int.floor (Y ω)
    let D := fun ω => Y ω-(F ω:ℝ)
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (P[|{ω | s < Y ω}]).real {ω | s+t < Y ω} = P.real {ω | t < Y ω} ∧
      P.real {ω | t < Y ω} = Real.exp (-rate*t)) ∧
    (∀ n : ℕ, ∀ A : Set ℝ, MeasurableSet A →
      P {ω | F ω=(n:ℤ) ∧ D ω∈A} = P {ω | (n:ℝ)<Y ω} * P {ω | Y ω<1 ∧ Y ω∈A}) ∧
    (∀ n : ℕ, (P[|{ω | F ω=(n:ℤ)}]).map D = (P[|{ω | Y ω<1}]).map Y) ∧
    IndepFun F D P ∧ P.map (fun ω => F ω+1) =
      ((geometricMeasure (exponentialFloorGeometricParameter rate hr)).map Nat.succ).map
        (fun k : ℕ => (k:ℤ)) := by
  intro F D
  have hres := (source_exponential_conditional_probability P Y hm rate hr hl).1
  have tail (t : ℝ) (ht : 0 ≤ t) : P {ω | t<Y ω}=ENNReal.ofReal (Real.exp (-rate*t)) := by
    change P (Y ⁻¹' Ioi t) = _
    rw [← Measure.map_apply hm measurableSet_Ioi,hl,ExponentialMeasureMemoryless.expMeasure_tail_formula rate hr t ht]
  have tailpos (t : ℝ) (ht : 0 ≤ t) : P {ω | t<Y ω} ≠ 0 := by
    rw [tail t ht]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have noatom (n : ℕ) : ∀ᵐ ω ∂P, Y ω ≠ (n:ℝ) := by
    rw [ae_iff]
    change P {ω | ¬ Y ω ≠ (n:ℝ)}=0
    simp only [not_not]
    change P (Y ⁻¹' {(n:ℝ)})=0
    rw [← Measure.map_apply hm (measurableSet_singleton _),hl,expMeasure,gammaMeasure,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  have cell (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
      P {ω | F ω=(n:ℤ) ∧ D ω∈A} = P {ω | (n:ℝ)<Y ω} * P {ω | Y ω<1 ∧ Y ω∈A} := by
    have h := congrArg (fun μ : Measure ℝ => μ (Iio 1 ∩ A)) (hres n (Nat.cast_nonneg _))
    rw [Measure.map_apply (hm.sub_const _) (measurableSet_Iio.inter hA),
      Measure.map_apply hm (measurableSet_Iio.inter hA),
      cond_apply' ((measurableSet_Iio.inter hA).preimage (hm.sub_const _))] at h
    have hs : P {ω | F ω=(n:ℤ) ∧ D ω∈A} =
        P ({ω | (n:ℝ)<Y ω} ∩ (fun ω => Y ω-n) ⁻¹' (Iio 1 ∩ A)) := by
      apply measure_congr
      filter_upwards [noatom n] with ω hn
      change ((Int.floor (Y ω)=(n:ℤ)) ∧ Y ω-(Int.floor (Y ω):ℝ)∈A) =
        ((n:ℝ)<Y ω ∧ Y ω-n<1 ∧ Y ω-n∈A)
      apply propext
      constructor
      · rintro ⟨he,hv⟩
        have hb := Int.floor_eq_iff.mp he
        simp only [Int.cast_natCast] at hb
        exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hn),by linarith [hb.2],by simpa [he] using hv⟩
      · rintro ⟨hlo,hhi,hv⟩
        have he : Int.floor (Y ω)=(n:ℤ) := Int.floor_eq_iff.mpr (by
          simp only [Int.cast_natCast]; exact ⟨hlo.le,by linarith⟩)
        exact ⟨he,by simpa [he] using hv⟩
    change _ = P {ω | Y ω<1 ∧ Y ω∈A} at h
    rw [hs,←h,←mul_assoc,ENNReal.mul_inv_cancel (tailpos n (Nat.cast_nonneg _)) (measure_ne_top _ _),one_mul]
  have hcond (n : ℕ) : (P[|{ω | F ω=(n:ℤ)}]).map D = (P[|{ω | Y ω<1}]).map Y := by
    have hf := cell n univ MeasurableSet.univ
    simp only [mem_univ,and_true] at hf
    have mD : Measurable D := hm.sub ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp (Int.measurable_floor.comp hm))
    ext A hA
    rw [Measure.map_apply mD hA,Measure.map_apply hm hA,
      cond_apply' (hA.preimage mD),cond_apply' (hA.preimage hm)]
    change (P {ω | F ω=(n:ℤ)})⁻¹ * P {ω | F ω=(n:ℤ) ∧ D ω ∈ A} =
      (P {ω | Y ω<1})⁻¹ * P {ω | Y ω<1 ∧ Y ω∈A}
    rw [hf,cell n A hA,ENNReal.mul_inv (Or.inl (tailpos n (Nat.cast_nonneg _))) (Or.inl (measure_ne_top P _))]
    calc
      _ = (P {ω | (n:ℝ)<Y ω})⁻¹ * P {ω | (n:ℝ)<Y ω} *
        ((P {ω | Y ω<1})⁻¹ * P {ω | Y ω<1 ∧ Y ω∈A}) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (tailpos n (Nat.cast_nonneg _)) (measure_ne_top _ _),one_mul]

  have mind : IndepFun F D P := by
    apply independent_of_constant_floor_condition P F D (Int.measurable_floor.comp hm)
      (hm.sub ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp (Int.measurable_floor.comp hm)))
      ((P[|{ω | Y ω<1}]).map Y)
    intro z hz
    by_cases hnon : 0 ≤ z
    · simpa [Int.toNat_of_nonneg hnon] using hcond z.toNat
    · exfalso
      apply hz
      have hne : ∀ᵐ ω ∂P, F ω ≠ z := by
        filter_upwards [geoexp_floor_nonnegative_ae P Y hm rate hl] with ω hω
        intro he
        exact hnon (he ▸ (Int.floor_nonneg.mpr hω : 0 ≤ F ω))
      simpa using ae_iff.mp hne
  refine ⟨?_,cell,hcond,mind,geoexp_integer_floor_positive_geometric P Y hm rate hr hl⟩
  · intro s t hs ht
    have hh := congrArg (fun μ : Measure ℝ => μ (Ioi t)) (hres s hs)
    rw [Measure.map_apply (hm.sub_const _) measurableSet_Ioi,Measure.map_apply hm measurableSet_Ioi] at hh
    have he : (fun ω => Y ω-s) ⁻¹' Ioi t = {ω | s+t < Y ω} := by
      ext ω
      change t < Y ω - s ↔ s+t < Y ω
      constructor <;> intro <;> linarith
    rw [he] at hh
    exact ⟨congrArg ENNReal.toReal hh,by rw [Measure.real,tail _ ht,ENNReal.toReal_ofReal (Real.exp_pos _).le]⟩

end ProSto.Poisson
