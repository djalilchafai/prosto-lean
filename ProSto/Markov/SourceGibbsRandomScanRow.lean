import ProSto.Markov.SourceGibbsCoordinateConditional
import ProSto.Markov.SourceCountableUniformMeasures

/-! The printed indicator and the random-scan row obtained by replacing one coordinate. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

private instance uniformOfFinset_univ_probability {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  classical
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact ENNReal.div_self (by simp) (by simp)
variable {F : Type*} [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F] {d : ℕ}

def gibbsRandomScanRow (μ : Measure (Fin d → F)) (q : Fin d → ℝ≥0∞) (x : Fin d → F) : Measure (Fin d → F) :=
  Measure.sum (fun i => q i • (gibbsConditionalCoordinate μ i x).map (Function.update x i))

theorem gibbs_corrected_resampling_kernel (μ : Measure (Fin d → F)) [IsProbabilityMeasure μ]
    (pos : ∀ x, 0 < μ {x}) (q : Fin d → ℝ≥0∞) (sum : ∑' i, q i = 1) :
    (∀ x, IsProbabilityMeasure (gibbsRandomScanRow μ q x)) ∧
    (∀ x y, gibbsRandomScanRow μ q x {y} =
      ∑' i, q i * ((gibbsCoordinateFiber i x).indicator
        (fun v => gibbsConditionalCoordinate μ i x {v i}) y)) ∧
    ∀ x y, μ {x} * gibbsRandomScanRow μ q x {y} = μ {y} * gibbsRandomScanRow μ q y {x} := by
  classical
  have data i x := gibbs_original_conditional_coordinate μ pos μ id measurable_id (by simp) i x
  have prob i x : IsProbabilityMeasure (gibbsConditionalCoordinate μ i x) := (data i x).2.2.1
  have mup (i : Fin d) (x : Fin d → F) : Measurable (Function.update x i) := measurable_of_countable _
  have setEq (i : Fin d) (x y : Fin d → F) (fy : y ∈ gibbsCoordinateFiber i x) :
      Function.update x i (y i) = y := by
    funext j
    by_cases h : j=i
    · subst j;simp
    · rw [Function.update_of_ne h]; exact ((data i x).1 y).mp fy j h |>.symm
  have row (x y : Fin d → F) : gibbsRandomScanRow μ q x {y} = ∑' i, q i *
      ((gibbsCoordinateFiber i x).indicator (fun v => gibbsConditionalCoordinate μ i x {v i}) y) := by
    rw [gibbsRandomScanRow,Measure.sum_apply _ (measurableSet_singleton y)]
    apply tsum_congr;intro i
    rw [smul_apply,smul_eq_mul,Measure.map_apply (mup i x) (measurableSet_singleton y)]
    by_cases fy : y ∈ gibbsCoordinateFiber i x
    · rw [indicator_of_mem fy,show Function.update x i ⁻¹' {y} = {y i} by
        ext t; constructor
        · intro h;exact (Function.update_self ..).symm.trans (congrFun (show Function.update x i t = y from h) i)
        · rintro rfl;exact setEq i x y fy]
    · rw [indicator_of_notMem fy,show Function.update x i ⁻¹' {y} = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        apply fy
        rw [←show Function.update x i t = y from ht]
        exact ((data i x).1 _).mpr (fun j hj => Function.update_of_ne hj _ _)]
      simp
  refine ⟨fun x => ⟨?_⟩,row,?_⟩
  · rw [gibbsRandomScanRow,Measure.sum_apply _ MeasurableSet.univ]
    have entry i : (q i • (gibbsConditionalCoordinate μ i x).map (Function.update x i)) univ = q i := by
      let := prob i x
      rw [smul_apply,smul_eq_mul,Measure.map_apply (mup i x) MeasurableSet.univ]
      simp
    simpa only [entry] using sum
  · intro x y
    rw [row,row,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    apply tsum_congr;intro i
    have sym : y ∈ gibbsCoordinateFiber i x ↔ x ∈ gibbsCoordinateFiber i y :=
      ⟨Eq.symm,Eq.symm⟩
    by_cases fy : y ∈ gibbsCoordinateFiber i x
    · have same : gibbsCoordinateFiber i y = gibbsCoordinateFiber i x := by
        ext v;change (_ = gibbsDeletedCoordinate i y) ↔ _ = gibbsDeletedCoordinate i x
        rw [show gibbsDeletedCoordinate i y = gibbsDeletedCoordinate i x from fy]
      rw [indicator_of_mem fy,indicator_of_mem (sym.mp fy),(data i x).2.2.2.2,(data i y).2.2.2.2,
        setEq i x y fy,setEq i y x (sym.mp fy),same];ac_rfl
    · simp [indicator_of_notMem fy,indicator_of_notMem (mt sym.mpr fy)]

/-- In dimension one with a uniform binary target the printed matrix has
row mass one half. The actual coordinate replacement gives both outcomes mass one half. -/
theorem gibbs_printed_coordinate_indicator_counterexample :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Fin 2))
    let q := fun _ : Fin 1 => (1 : ℝ≥0∞)
    let printed := fun x y : Fin 1 → Fin 2 => ∑' i, q i *
      (if x i = y i then gibbsConditionalCoordinate μ i x {y i} else 0)
    (∀ x, (∑' y, printed x y) = (1/2 : ℝ≥0∞)) ∧
      (∀ x y, gibbsRandomScanRow μ q x {y} = 1/2) ∧
      ¬ (∀ x, (∑' y, printed x y) = 1) := by
  classical
  intro μ q printed
  have atoms (x : Fin 1 → Fin 2) : μ {x} = 1/2 := by
    rw [show μ {x} = _ from Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
    simp [Fintype.card_fun]
  have pos x : 0 < μ {x} := by rw [atoms];norm_num
  have one (i : Fin 1) (x : Fin 1 → Fin 2) : gibbsCoordinateFiber i x = univ := by
    apply eq_univ_iff_forall.mpr
    intro v; apply funext;intro j;exact False.elim (j.prop (Subsingleton.elim _ _))
  have cond (i : Fin 1) (x : Fin 1 → Fin 2) (t : Fin 2) : gibbsConditionalCoordinate μ i x {t} = 1/2 := by
    rw [(gibbs_original_conditional_coordinate μ pos μ id measurable_id (by simp) i x).2.2.2.2,one,measure_univ,atoms];simp
  have pr (x y : Fin 1 → Fin 2) : printed x y = if x=y then 1/2 else 0 := by
    have eq : x 0 = y 0 ↔ x = y := ⟨fun h => funext (fun j => by simpa only [Subsingleton.elim j 0] using h),fun h => h ▸ rfl⟩
    simp [printed,q,tsum_fintype,Fin.sum_univ_one,cond,eq]
  have mass (x : Fin 1 → Fin 2) : (∑' y, printed x y) = 1/2 := by simp [pr]
  refine ⟨mass,fun x y => ?_,fun h => ?_⟩
  · rw [(gibbs_corrected_resampling_kernel μ pos q (by simp [q,tsum_fintype,Fin.sum_univ_one])).2.1]
    simp [one,cond,q,tsum_fintype,Fin.sum_univ_one]
  · have eq := (mass (fun _ => 0)).symm.trans (h _)
    norm_num at eq
/-- The uniform choice is on the d update indices. An infinite countable
alphabet admits no uniform probability with equal singleton masses. -/
theorem gibbs_uniform_index_choice [NeZero d] [Infinite F] :
    (let q := Measure.uniformOfFinset (Finset.univ : Finset (Fin d))
     IsProbabilityMeasure q ∧ ∀ i : Fin d, q {i} = (d : ℝ≥0∞)⁻¹ ∧ 0 < q {i}) ∧
    ¬ ∃ μ : Measure F, IsProbabilityMeasure μ ∧ ∃ c, ∀ x, μ {x}=c := by
  refine ⟨⟨inferInstance,fun i => ?_⟩,countably_infinite_no_uniform_probability⟩
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
  simp

end ProSto.Markov
