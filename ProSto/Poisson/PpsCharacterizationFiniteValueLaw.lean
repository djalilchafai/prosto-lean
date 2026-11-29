import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Poisson.PpsCharacterizationIncrementSums

/-! Source `pps-carac` (ii) ⇒ (i): actual ordered-grid trajectory laws
are determined by the stated independent Poisson increments and N_0=0.
The reconstruction is the explicit partial-sum map. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_source_grid_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hII : PpsSourcePoissonIncrements P N rate)
    (n : ℕ) (time : Fin (n+1) → ℝ) (hnonneg : ∀ i, 0 ≤ time i) (hm : Monotone time) :
    HasLaw (fun ω (i : Fin n) => N ω (time i.succ) - N ω (time i.castSucc))
      (Measure.pi (fun i : Fin n => poissonMeasure (Real.toNNReal (rate*(time i.succ-time i.castSucc))))) P := by
  have hgrid (i : Fin n) : time i.castSucc ≤ time i.succ := hm (by change i.val ≤ i.val+1; omega)
  exact (hII.1 n time hnonneg hgrid).hasLaw_pi
    (fun i => hII.2 _ _ (hnonneg i.castSucc) (hgrid i))

theorem pps_source_ordered_value_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hII : PpsSourcePoissonIncrements P N rate)
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (n : ℕ) (time : Fin (n+1) → ℝ) (hnonneg : ∀ i, 0 ≤ time i)
    (hm : Monotone time) (hstart : time 0 = 0) :
    HasLaw (fun ω (i : Fin (n+1)) => N ω (time i))
      ((Measure.pi (fun i : Fin n => poissonMeasure (Real.toNNReal (rate*(time i.succ-time i.castSucc))))).map
        (ppsSourceIncrementSums n)) P := by
  have hinc := pps_source_grid_increment_law P N rate hII n time hnonneg hm
  have hsum : HasLaw (ppsSourceIncrementSums n)
      ((Measure.pi (fun i : Fin n => poissonMeasure (Real.toNNReal (rate*(time i.succ-time i.castSucc))))).map
        (ppsSourceIncrementSums n))
      (Measure.pi (fun i : Fin n => poissonMeasure (Real.toNNReal (rate*(time i.succ-time i.castSucc))))) :=
    ⟨(ppsSourceIncrementSums_measurable n).aemeasurable, rfl⟩
  apply (hsum.fun_comp hinc).congr
  filter_upwards [hzero, hmono] with ω h0 hω
  have hgrid : Monotone (fun i => N ω (time i)) :=
    fun i j hij => hω _ _ (hnonneg i) (hm hij)
  exact (ppsSourceIncrementSums_recovers n (fun i => N ω (time i)) hgrid (by rw [hstart]; exact h0)).symm

end ProSto.Poisson
