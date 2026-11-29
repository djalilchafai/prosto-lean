import ProSto.Markov.SourceSetVisitCounts
import ProSto.Markov.FiniteSourceRecurrentCapture
import ProSto.Markov.InvariantTransientDominatedLimit

/-! The alternative finite-state capture proof using incoming transient Green
series, the recurrent-set marginal and the event of never visiting the set. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finite_transient_green_and_capture (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y = 1) (x : E) :
    let R := {y | sourceStateRecurrent K hr y}
    let P := (canonicalSourceLawFrom K hr x).measure
    (∀ y, sourceStateTransient K hr y →
      (∑' n, countableKernelPower K n x y) = kernelGreenPotential K x y ∧
      kernelGreenPotential K x y < ⊤ ∧ Tendsto (fun n => countableKernelPower K n x y) atTop (𝓝 0)) ∧
      (∀ n, ∑' y, countableKernelPower K n x y = 1) ∧
      Tendsto (fun n => P {w | w n ∈ R}) atTop (𝓝 1) ∧ R.Nonempty ∧
      P {w | sourcePathFirstHit R w = ⊤} = P {w | setVisitCountFrom R 0 w = 0} ∧
      (∀ n, P {w | setVisitCountFrom R 0 w = 0} ≤ P {w | w n ∉ R}) ∧
      P {w | sourcePathFirstHit R w = ⊤} = 0 := by
  classical
  intro R P
  letI : IsProbabilityMeasure P := (canonicalSourceLawFrom K hr x).probability
  have green (y : E) (ht : sourceStateTransient K hr y) :=
    canonicalGreen_incoming_finite_of_returnProbability_lt_one K hr y ht x
  have tend (y : E) (ht : sourceStateTransient K hr y) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top (green y ht)
  have outside (n : ℕ) : P {w | w n ∉ R} = ∑ y ∈ Rᶜ.toFinset, countableKernelPower K n x y := by
    rw [←show (fun w : ℕ → E => w n) ⁻¹' (↑(Rᶜ.toFinset) : Set E) = {w | w n ∉ R} by simp; rfl,
      ←sum_measure_preimage_singleton Rᶜ.toFinset (fun y _ => (measurable_pi_apply n) (measurableSet_singleton y))]
    exact Finset.sum_congr rfl (fun y _ => canonicalSourceLawFrom_marginal K hr x n y)
  have van : Tendsto (fun n => P {w | w n ∉ R}) atTop (𝓝 0) := by
    simp only [outside]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Rᶜ.toFinset (fun y hy =>
      tend y ((sourceStateTransient_iff_not_recurrent K hr y).mpr (Set.mem_toFinset.mp hy)))
  have inside : Tendsto (fun n => P {w | w n ∈ R}) atTop (𝓝 1) := by
    have lim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) van (Or.inl ENNReal.one_ne_top)
    simp only [tsub_zero] at lim
    refine lim.congr (fun n => ?_)
    change 1 - P ((fun w : ℕ → E => w n) ⁻¹' Rᶜ) = _
    rw [←prob_compl_eq_one_sub (μ:=P) (((Rᶜ).to_countable.measurableSet).preimage (measurable_pi_apply n))]
    congr 1
    ext w;simp
  have nonempty : R.Nonempty := by
    by_contra! no
    simp [no] at inside
  have eqEvent := (setVisitCount_no_hit_events (fun w : ℕ → E => w) R).2
  have bound (n : ℕ) : P {w | sourcePathFirstHit R w=⊤} ≤ P {w | w n ∉ R} :=
    measure_mono (fun w hw hn => (sourcePathFirstHit_eq_top_iff R w).mp hw ⟨n,hn⟩)
  refine ⟨fun y ht => ⟨rfl,lt_top_iff_ne_top.mpr (green y ht),tend y ht⟩,
    fun n => ?_,inside,nonempty,congrArg P eqEvent,fun n => (congrArg P eqEvent) ▸ bound n,
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds van bound)⟩
  exact countableKernelPower_row_sum K hr n x
end ProSto.Markov
