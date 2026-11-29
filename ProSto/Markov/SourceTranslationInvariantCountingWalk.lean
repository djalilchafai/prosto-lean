import ProSto.Markov.SourcePositiveNullInvariantMeasures
import Mathlib.MeasureTheory.Group.Measure

/-! The counting/Haar argument and the fair walk on the integers,
French Markov chapter lines 1983–1990. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- A column of a left-translation-invariant matrix permutes the identity row,
even if the countable discrete group is noncommutative. -/
theorem group_translation_kernel_counting {G : Type*} [Group G] [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (K : G → G → ℝ≥0∞) (hr : ∀ x,∑' y,K x y=1)
    (ht : ∀ g x y,K (g*x) (g*y)=K x y) :
    (∀ y,∑' x,K x y=1) ∧ chapterInvariantMeasure K Measure.count := by
  have col (y : G) : ∑' x,K x y=1 := by
    let e : G ≃ G :=
      { toFun := fun x => x⁻¹*y
        invFun := fun z => y*z⁻¹
        left_inv := by intro x; simp
        right_inv := by intro z; simp [mul_assoc] }
    calc
      (∑' x,K x y) = ∑' x,K 1 (e x) := tsum_congr fun x => by simpa [e] using (ht x⁻¹ x y).symm
      _ = ∑' z,K 1 z := e.tsum_eq _
      _ = 1 := hr _
  refine ⟨col,?_,fun x => (Measure.count_singleton x).trans_ne ENNReal.one_ne_top,fun y => ?_⟩
  · intro hz
    have h := Measure.count_singleton (1 : G)
    simp [hz] at h
  · simpa only [Measure.count_singleton,mul_one] using col y

/-- Any choice of normalization of the discrete Haar measure is invariant. -/
theorem group_translation_kernel_haar {G : Type*} [Group G] [Countable G]
    [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (K : G → G → ℝ≥0∞) (hr : ∀ x,∑' y,K x y=1)
    (ht : ∀ g x y,K (g*x) (g*y)=K x y) (μ : Measure G) [Measure.IsHaarMeasure μ] :
    μ = μ {1} • Measure.count ∧ chapterInvariantMeasure K μ ∧ sourceKernelLawMeasure K μ 1=μ := by
  have atoms (x : G) := Measure.haar_singleton μ x
  have he : μ = μ {1} • Measure.count := Measure.ext_of_singleton (fun x => by simp [atoms x])
  have col := (group_translation_kernel_counting K hr ht).1
  have hf (x : G) : μ {x} ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hμ : chapterInvariantMeasure K μ := by
    refine ⟨NeZero.ne μ,hf,fun y => ?_⟩
    simp only [atoms,ENNReal.tsum_mul_right,col,one_mul]
  exact ⟨he,hμ,((invariant_measure_balance_and_fixed_point K μ hμ.1 hf).2.1).mp hμ⟩

theorem integer_counting_excludes_positive_recurrence :
    let K := symmetricIntegerWalkKernel
    let hr := symmetric_integer_walk_row_sum
    (∀ x y,sourceKernelLeads K x y) ∧ chapterInvariantMeasure K Measure.count ∧
      Measure.count (univ : Set ℤ)=⊤ ∧
      (∀ x,¬chapterPositiveRecurrent K hr x) ∧
      ((∀ x,chapterNullRecurrent K hr x) ∨ (∀ x,sourceStateTransient K hr x)) := by
  intro K hr
  have mass : Measure.count (univ : Set ℤ)=⊤ := Measure.count_apply_infinite infinite_univ
  have hc : chapterInvariantMeasure K Measure.count := by
    refine ⟨?_,fun x => (Measure.count_singleton x).trans_ne ENNReal.one_ne_top,fun y => ?_⟩
    · intro h; simp [h] at mass
    · simp only [Measure.count_singleton,mul_one]
      have symm (z : ℤ) : K z y=K y z := by
        simp only [K,symmetricIntegerWalkKernel,integerWalkStepKernel_diagonals,ENNReal.one_sub_inv_two]
        split_ifs <;> first | rfl | omega
      simpa only [symm] using hr y
  have no (x : ℤ) : ¬chapterPositiveRecurrent K hr x := by
    rintro ⟨hrec,fin⟩
    have h := invariantWeight_total_eq_mass_mul_meanReturnTime K hr (fun _ => 1)
      (by simpa only [Measure.count_singleton] using hc.2.2) (fun _ => ENNReal.one_ne_top)
      ⟨0,zero_lt_one⟩ symmetric_integer_walk_irreducible.2 x ((sourceStateRecurrent_iff_actual_return _ _ _).mp hrec)
    simp only [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,one_mul] at h
    exact fin.ne h.symm
  refine ⟨symmetric_integer_walk_irreducible.2,hc,mass,no,?_⟩
  by_cases hrec : sourceStateRecurrent K hr 0
  · left
    intro x
    have hx := sourceStateRecurrent_of_leads K hr hrec (symmetric_integer_walk_irreducible.2 0 x)
    exact ⟨hx,by_contra (fun ht => no x ⟨hx,lt_top_iff_ne_top.mpr ht⟩)⟩
  · right
    intro x
    apply (sourceStateTransient_iff_not_recurrent K hr x).mpr
    exact fun hx => hrec (sourceStateRecurrent_of_leads K hr hx (symmetric_integer_walk_irreducible.2 x 0))

theorem integer_green_and_null_recurrence (x : ℤ) :
    let K := symmetricIntegerWalkKernel
    let hr := symmetric_integer_walk_row_sum
    kernelGreenPotential K x x=kernelGreenPotential K 0 0 ∧
    kernelGreenPotential K x x=⊤ ∧ sourceStateRecurrent K hr x ∧ chapterNullRecurrent K hr x := by
  intro K hr
  have hrec := symmetric_integer_walk_all_recurrent x
  have green := (sourceStateRecurrent_iff_green K hr x).mp hrec
  have no := integer_counting_excludes_positive_recurrence.2.2.2.1 x
  exact ⟨green.trans symmetric_integer_walk_green_infinite.symm,green,hrec,
    ⟨hrec,by_contra (fun ht => no ⟨hrec,lt_top_iff_ne_top.mpr ht⟩)⟩⟩

end ProSto.Markov
