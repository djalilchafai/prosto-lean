import ProSto.Basics.StableLevyDenseRightApproxConvergence
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The actual càdlàg trajectory space with its cylindrical sigma algebra.
The countable dense observations separate paths and generate every real-time
coordinate. This is a measurable-space prerequisite, not a claim that the
Skorokhod topology or trajectory weak convergence has already been proved. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

abbrev StableLevyCadlagPath := {f : ℝ≥0 → ℝ // IsCadlag f}

def stableLevyCadlagDenseObservation (x : StableLevyCadlagPath) : ℕ → ℝ :=
  fun i => x.val (stableLevyCanonicalDenseTimes i)

instance stableLevyCadlagPath_measurableSpace : MeasurableSpace StableLevyCadlagPath :=
  MeasurableSpace.comap stableLevyCadlagDenseObservation inferInstance

theorem stableLevyCadlagDenseObservation_measurable : Measurable stableLevyCadlagDenseObservation :=
  comap_measurable _

theorem stableLevyCadlagPath_right_approx (x : StableLevyCadlagPath) (t : ℝ≥0) :
    Tendsto (fun n => x.val (stableLevyCanonicalDenseTimes
      (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n)))
      atTop (𝓝 (x.val t)) := by
  have hq := (tendsto_comap : Tendsto stableLevyCanonicalDenseTimes
    (stableLevyRightTimeFilter stableLevyCanonicalDenseTimes t) (𝓝[Ioi t] t)).comp
      (stableLevyDenseRightApprox_tendsto_filter _ stableLevyCanonicalDenseTimes_dense t)
  exact (x.property.isRightContinuous t).tendsto.comp hq

theorem stableLevyCadlagDenseObservation_injective : Function.Injective stableLevyCadlagDenseObservation := by
  intro x y hxy
  apply Subtype.ext
  funext t
  apply tendsto_nhds_unique (stableLevyCadlagPath_right_approx x t)
  have he : (fun n => x.val (stableLevyCanonicalDenseTimes
      (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n))) =
      (fun n => y.val (stableLevyCanonicalDenseTimes
      (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n))) := by
    funext n
    exact congrFun hxy _
  rw [he]
  exact stableLevyCadlagPath_right_approx y t

theorem stableLevyCadlagPath_eval_measurable (t : ℝ≥0) :
    Measurable (fun x : StableLevyCadlagPath => x.val t) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n (x : StableLevyCadlagPath) => x.val (stableLevyCanonicalDenseTimes
      (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n)))
  · intro n
    change Measurable (fun x : StableLevyCadlagPath => stableLevyCadlagDenseObservation x
      (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n))
    exact (measurable_pi_apply (stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t n)).comp stableLevyCadlagDenseObservation_measurable
  · exact tendsto_pi_nhds.mpr (fun x => stableLevyCadlagPath_right_approx x t)

theorem stableLevyCadlagPath_measurable_iff {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StableLevyCadlagPath) :
    Measurable F ↔ ∀ t, Measurable (fun ω => (F ω).val t) := by
  constructor
  · intro h t
    exact (stableLevyCadlagPath_eval_measurable t).comp h
  · intro h
    apply measurable_comap_iff.mpr
    exact measurable_pi_iff.mpr (fun i => h (stableLevyCanonicalDenseTimes i))

theorem stableLevyCadlagPath_cylindrical_sigma :
    (inferInstance : MeasurableSpace StableLevyCadlagPath) =
      MeasurableSpace.comap (fun x : StableLevyCadlagPath => x.val)
        (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
  apply le_antisymm
  · have hm : Measurable (fun f : ℝ≥0 → ℝ => fun i => f (stableLevyCanonicalDenseTimes i)) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
    exact MeasurableSpace.comap_le_comap_of_eq_comp _ hm rfl
  · exact (measurable_pi_iff.mpr stableLevyCadlagPath_eval_measurable).comap_le

end ProSto.Basics
