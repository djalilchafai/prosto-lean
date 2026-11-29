import ProSto.Poisson.BernoulliPoissonSourcePoissonObservationLaw

/-! The ordered Poisson increments at ch-poisson.tex lines 747–748. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- For any realization of the simple Poisson path law and any nondecreasing
grid, the actual consecutive increments are independent Poisson variables. -/
theorem source_ordered_poisson_increment_analogy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℝ≥0 → ℕ) (c : ℝ) (hc : 0<c)
    (hN : HasLaw N (sourcePoissonProcessLaw c) P) {k : ℕ}
    (t : Fin (k+1) → ℝ≥0) (ht : Monotone t) :
    let D := fun (i : Fin k) ω => N ω (t i.succ)-N ω (t i.castSucc)
    let μ := fun i : Fin k => poissonMeasure (Real.toNNReal (c*((t i.succ:ℝ)-(t i.castSucc:ℝ))))
    iIndepFun D P ∧ (∀ i, HasLaw (D i) (μ i) P) ∧ HasLaw (fun ω i => D i ω) (Measure.pi μ) P := by
  intro D μ
  let W := sourcePoissonWaitLaw c
  have : IsProbabilityMeasure W := sourcePoissonWaitLaw_isProbability c hc
  let d := fun (i : Fin k) (x : ℝ≥0 → ℕ) => x (t i.succ)-x (t i.castSucc)
  have md (i : Fin k) : Measurable (d i) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have canon (i : Fin k) : HasLaw (fun w => d i (sourcePoissonPath w)) (μ i) W :=
    pps_counting_increment_poisson_law W (fun j w => w j) (fun j => measurable_pi_apply j)
      c hc (sourcePoissonWaitLaw_coordinate_law c hc) (sourcePoissonWaitLaw_independent c hc)
      _ _ (ht (Fin.castSucc_le_succ i))
  have ic := pps_counting_increment_families_independent W (fun j w => w j) (fun j => measurable_pi_apply j)
    c hc (sourcePoissonWaitLaw_coordinate_law c hc) (sourcePoissonWaitLaw_independent c hc) k t ht
  have transfer {E : Type} [MeasurableSpace E] (g : (ℝ≥0 → ℕ) → E) (hg : Measurable g)
      (Q : Measure E) (law : HasLaw (fun w => g (sourcePoissonPath w)) Q W) : HasLaw (fun ω => g (N ω)) Q P := by
    have hc' : HasLaw g (Q) (sourcePoissonProcessLaw c) := by
      refine ⟨hg.aemeasurable,?_⟩
      rw [sourcePoissonProcessLaw,Measure.map_map hg measurable_sourcePoissonPath]
      exact law.map_eq
    exact hc'.fun_comp hN
  have marg := fun i => transfer (d i) (md i) (μ i) (canon i)
  have joint := transfer (fun x i => d i x) (measurable_pi_iff.mpr md) (Measure.pi μ) (ic.hasLaw_pi canon)
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi marg).mpr joint,marg,joint⟩

end ProSto.Poisson
