import ProSto.Markov.PeriodSourceTheorem
import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! The genuine chain traverses its cyclic classes on a single full-measure event. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E] [DecidableEq E]

theorem source_period_cyclic_trajectory (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (z : E)
    (S : SourceMarkovProcess Ω E) (hS : S.transition=realKernelENN K) :
    ∀ᵐ ω ∂S.measure, ∀ n, (sourcePeriodIndex K hir z (S.trajectory ω n)).val =
      ((sourcePeriodIndex K hir z (S.trajectory ω 0)).val+n)%sourceKernelPeriod K z := by
  have hb := (realKernelPower_bounds_and_convolution_summable K hK hr).2
  have one (n : ℕ) (x y : E) : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 = x → S.trajectory ω n = y →
      (sourcePeriodIndex K hir z y).val=((sourcePeriodIndex K hir z x).val+n)%sourceKernelPeriod K z := by
    by_cases hp : 0 < realKernelPower K n x y
    · exact ae_of_all _ fun _ _ _ => sourcePeriodIndex_power K hK hr hir z hp
    · have hzero : countableKernelPower S.transition n x y = 0 := by
        rw [hS]
        exact le_antisymm (le_of_not_gt (fun hh => hp ((realKernelPower_pos_iff_countableKernelPower_pos K hK hb _ _ _).mpr hh))) bot_le
      have ha : ∀ᵐ ω ∂S.measure, ¬(S.trajectory ω 0=x ∧ S.trajectory ω n=y) := by
        apply ae_iff.mpr
        simpa [sourceMarkovProcess_initial_final_joint,hzero]
      filter_upwards [ha] with ω hω hx hy
      exact (hω ⟨hx,hy⟩).elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ae_all_iff.mpr (one n x)] with ω hω
  exact fun n => hω n _ _ rfl rfl

theorem source_period_class_law_support (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (z : E)
    (S : SourceMarkovProcess Ω E) (hS : S.transition=realKernelENN K)
    (i : Fin (sourceKernelPeriod K z)) (hstart : ∀ x, 0<S.initialLaw x → x ∈ sourcePeriodClass K hir z i) :
    ∀ n y, 0 < (S.measure.map (fun ω => S.trajectory ω n)) {y} →
      (sourcePeriodIndex K hir z y).val = (i.val+n)%sourceKernelPeriod K z := by
  have each (x : E) : ∀ᵐ ω ∂S.measure, S.trajectory ω 0=x → x ∈ sourcePeriodClass K hir z i := by
    by_cases hh : 0 < S.initialLaw x
    · exact ae_of_all _ fun _ _ => hstart x hh
    · have ha : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ≠ x := by
        apply ae_iff.mpr
        simpa [S.initial_atom,le_antisymm (le_of_not_gt hh) bot_le]
      filter_upwards [ha] with ω hω h
      exact (hω h).elim
  have ha : ∀ᵐ ω ∂S.measure, sourcePeriodIndex K hir z (S.trajectory ω 0)=i := by
    filter_upwards [ae_all_iff.mpr each] with ω hω
    exact hω _ rfl
  intro n y hy
  by_contra hne
  have hbad : ∀ᵐ ω ∂S.measure, S.trajectory ω n ≠ y := by
    filter_upwards [ha,source_period_cyclic_trajectory K hK hr hir z S hS] with ω hh hc h
    exact hne (by simpa [h,hh] using hc n)
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton _)] at hy
  change 0 < S.measure {ω | S.trajectory ω n=y} at hy
  exact hy.ne' (by simpa using ae_iff.mp hbad)

def sourceKernelAperiodic (K : E → E → ℝ) : Prop := ∀ x, sourceKernelPeriod K x=1

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem source_kernel_aperiodic_iff_period_one (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (z : E) :
    sourceKernelAperiodic K ↔ sourceKernelPeriod K z=1 :=
  ⟨fun ha => ha z,fun hz x => (sourceKernelPeriod_eq K hK hr hir x z).trans hz⟩

end ProSto.Markov
