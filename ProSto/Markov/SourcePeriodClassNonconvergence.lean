import ProSto.Markov.SourcePeriodTrajectoryClasses
import ProSto.Appendices.SourceTotalVariationConvergence

/-! A single initial cyclic class prevents ordinary weak convergence at period > 1. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E] [DecidableEq E] [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

def sourceProcessMarginalProbability (S : SourceMarkovProcess Ω E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨S.measure.map (fun ω => S.trajectory ω n),
    (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).mpr S.probability⟩

theorem source_period_nonconvergence_of_one_initial_class (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y=1) (hir : RealKernelIrreducible K) (z : E)
    (S : SourceMarkovProcess Ω E) (hS : S.transition=realKernelENN K) (hd : 1<sourceKernelPeriod K z)
    (i : Fin (sourceKernelPeriod K z)) (hi : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∈ sourcePeriodClass K hir z i) :
    ¬ ∃ η : ProbabilityMeasure E, Tendsto (sourceProcessMarginalProbability S) atTop (𝓝 η) := by
  let d := sourceKernelPeriod K z
  let C := sourcePeriodClass K hir z i
  let test : E → ℝ := C.indicator (fun _ => 1)
  have hp : 0<d := by dsimp [d];omega
  have hi' : i.val<d := i.isLt
  have hnext : (i.val+1)%d ≠ i.val := by
    by_cases h : i.val+1<d
    · rw [Nat.mod_eq_of_lt h]; omega
    · have e : i.val+1=d := by omega
      rw [e,Nat.mod_self]
      dsimp [d] at *;omega
  have aeclass := source_period_cyclic_trajectory K hK hr hir z S hS
  have every (n : ℕ) : ∀ᵐ ω ∂S.measure, test (S.trajectory ω (d*n))=1 ∧ test (S.trajectory ω (d*n+1))=0 := by
    filter_upwards [hi,aeclass] with ω hx hω
    change sourcePeriodIndex K hir z (S.trajectory ω 0)=i at hx
    have ha := hω (d*n)
    have hb := hω (d*n+1)
    rw [hx] at ha hb
    change _=(i.val+d*n)%d at ha
    change _=(i.val+(d*n+1))%d at hb
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi'] at ha
    rw [show i.val+(d*n+1)=i.val+1+d*n by omega,Nat.add_mul_mod_self_left] at hb
    have hh : S.trajectory ω (d*n) ∈ C := Fin.ext ha
    have ht : S.trajectory ω (d*n+1) ∉ C := fun h => hnext (hb.symm.trans (congrArg Fin.val h))
    simp [test,hh,ht]
  rintro ⟨η,hη⟩
  let Q := fun n => (sourceProcessMarginalProbability S n : Measure E)
  have htest := (ProSto.Appendices.sourceTotalVariation_convergence_weak (η:Measure E) Q).mpr hη
  have conv := htest test ⟨1, fun x => by by_cases hh : x∈C <;> simp [test,hh]⟩
  have grow (r : ℕ) : Tendsto (fun n : ℕ => d*n+r) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun n => (Nat.le_mul_of_pos_left n hp).trans (Nat.le_add_right _ _)) tendsto_id
  have eq (n : ℕ) : (∫ y, test y ∂Q n) = ∫ ω, test (S.trajectory ω n) ∂S.measure :=
    integral_map (sourceMarkovProcess_coordinate_measurable S n).aemeasurable (measurable_of_countable test).aestronglyMeasurable
  let := S.probability
  have first (n : ℕ) : (∫ y, test y ∂Q (d*n+0))=1 := by
    rw [Nat.add_zero,eq,integral_congr_ae ((every n).mono fun _ h => h.1)]
    simp
  have second (n : ℕ) : (∫ y, test y ∂Q (d*n+1))=0 := by
    rw [eq,integral_congr_ae ((every n).mono fun _ h => h.2)]
    simp
  have v0 := (conv.comp (grow 0)).congr (fun n => first n)
  have v1 := (conv.comp (grow 1)).congr (fun n => second n)
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds v0).trans (tendsto_nhds_unique v1 tendsto_const_nhds))

end ProSto.Markov
