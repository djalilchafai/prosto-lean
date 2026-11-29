import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The two directions and the existence assertion of Lévy's continuity
theorem for Euclidean random vectors, ch-rappels.tex lines 431–435. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Basics

/-- Pointwise convergence to the true limiting characteristic function
and weak convergence are equivalent, on the actual supplied spaces. -/
theorem source_levy_continuity_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω' → EuclideanSpace ℝ (Fin d))
    (hm : ∀ n, Measurable (X n)) (hy : Measurable Y) :
    TendstoInDistribution X atTop Y (fun _ => P) Q ↔
      ∀ t, Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (charFun (Q.map Y) t)) :=
  tendstoInDistribution_iff_tendsto_charFun (fun n => (hm n).aemeasurable) hy.aemeasurable

/-- Continuity only at zero of a pointwise limit yields an actual
probability law, unique with the prescribed characteristic function. The
identity vector on that probability space realizes the requested limit. -/
theorem source_levy_continuity_existence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hm : ∀ n, Measurable (X n)) (φ : EuclideanSpace ℝ (Fin d) → ℂ) (hc : ContinuousAt φ 0)
    (ht : ∀ t, Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (φ t))) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), charFun Q.toMeasure = φ ∧
      TendstoInDistribution X atTop id (fun _ => P) Q.toMeasure ∧
      ∀ R : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), charFun R.toMeasure = φ → R=Q := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨P.map (X n),
    (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance⟩
  have lim (t : E) : Tendsto (fun n => charFun ((μ n : ProbabilityMeasure E) : Measure E) t)
      atTop (𝓝 (φ t)) := ht t
  have tight := isTightMeasureSet_of_tendsto_charFun hc lim
  have ranges : {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range μ} =
      range (fun n => (μ n : Measure E)) := by
    ext ν
    constructor
    · rintro ⟨Q,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μ n,⟨n,rfl⟩,rfl⟩
  have hc' : IsCompact (closure (range μ)) := isCompact_closure_of_isTightMeasureSet (ranges.symm ▸ tight)
  obtain ⟨Q,_,g,hg,hr⟩ := hc'.tendsto_subseq fun n => subset_closure (show μ n∈range μ from ⟨n,rfl⟩)
  have eq : charFun Q.toMeasure = φ := funext fun t => tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hr) t) ((lim t).comp hg.tendsto_atTop)
  refine ⟨Q,eq,?_,?_⟩
  swap
  · intro R hR
    exact Subtype.ext (Measure.ext_of_charFun (μ:=R.toMeasure) (ν:=Q.toMeasure) (hR.trans eq.symm))
  apply (source_levy_continuity_iff P Q.toMeasure X id hm measurable_id).mpr
  simpa only [Measure.map_id,eq] using ht

end ProSto.Basics
