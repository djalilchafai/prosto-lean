import ProSto.Markov.SourceEhrenfestClassicalExample
import ProSto.Markov.SourceLatticeWalkLowDimensionFormulas

/-! Repairs for the k6 stages on `ch-markov.tex`: the lazy Ehrenfest chain has the
same invariant measures (line 4252–4253), and the planar walk is recurrent at every
state (line 4053). -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Lines 4252–4253: the coin-flip modification does not change the invariant
measures. For every weight finite on singletons (the chapter's convention for a
measure), invariance for the lazy kernel `(P+I)/2` is equivalent to invariance for
the Ehrenfest kernel `P`. -/
theorem source_ehrenfest_lazy_same_invariant_measures {d : ℕ} [NeZero d]
    (w : Fin (d+1) → ℝ≥0∞) (hw : ∀ y, w y ≠ ⊤) :
    InvariantENNWeight ehrenfestLazyEntry w ↔ InvariantENNWeight ehrenfestCountEntry w := by
  have expand (y : Fin (d+1)) : (∑' z, ehrenfestLazyEntry z y * w z) =
      2⁻¹ * (∑' z, ehrenfestCountEntry z y * w z) + 2⁻¹ * w y := by
    unfold ehrenfestLazyEntry
    simp_rw [add_mul, mul_assoc]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    congr 2
    rw [tsum_eq_single y (fun z hz => by simp [hz])]
    simp
  constructor
  · intro h y
    have e := (expand y).symm.trans (h y)
    have hy : 2⁻¹ * w y ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hw y)
    have e2 : 2⁻¹ * (∑' z, ehrenfestCountEntry z y * w z) = 2⁻¹ * w y := by
      have : 2⁻¹ * (∑' z, ehrenfestCountEntry z y * w z) + 2⁻¹ * w y =
          2⁻¹ * w y + 2⁻¹ * w y := by rw [e, ← two_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact (ENNReal.add_left_inj hy).mp this
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp e2
  · intro h y
    rw [expand, h y, ← mul_add, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Line 4053 ("P est récurrent pour d = 2"): every state of the planar simple walk
is recurrent, with infinite Green function. -/
theorem source_lattice_walk_planar_all_states_recurrent :
    let K := fun x y : Fin 2 → ℤ => latticeWalkStepKernel 2 (by decide) x {y}
    ∀ x, kernelGreenPotential K x x = ⊤ ∧
      sourceStateRecurrent K (fun a => probabilityMeasure_atom_sum (latticeWalkStepKernel 2 (by decide) a)
        ((latticeWalkStepKernel_markov 2 (by decide)).isProbabilityMeasure a)) x :=
  fun x => ⟨(lattice_walk_planar_recurrence x).2.1, (lattice_walk_planar_recurrence x).2.2⟩

end ProSto.Markov
