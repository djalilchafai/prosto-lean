import ProSto.Markov.SourceIrreducibleInvariantMeasureStructure

/-! Actual measure normalizations, positivity propagation and iteration of
the invariant equation along paths killed on returning, French lines 1847–1866. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

omit [Countable E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem measure_atom_and_total_normalizations (μ : Measure E) (hne : μ ≠ 0) :
    (∀ x : E, 0 < μ {x} → μ {x} ≠ ⊤ → ((μ {x})⁻¹ • μ) {x} = 1) ∧
    (μ univ ≠ ⊤ → IsProbabilityMeasure ((μ univ)⁻¹ • μ)) := by
  refine ⟨fun x hp hf => ENNReal.inv_mul_cancel hp.ne' hf,fun hf => ⟨?_⟩⟩
  exact ENNReal.inv_mul_cancel (by simpa using hne) hf

theorem invariant_measure_chain_setup (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y=1) (x : E) :
    ∃ L : SourceHomogeneousMarkovPathLaw (E:=E), L.initialLaw=ν ∧ L.transition=K :=
  ⟨canonicalSourceLaw ν hν K hr x,rfl,rfl⟩

theorem invariant_measure_power_propagation (K : E → E → ℝ≥0∞)
    (hi : ∀ u v, sourceKernelLeads K u v) (μ : Measure E) (hm : chapterInvariantMeasure K μ) :
    ∃ z : E, 0 < μ {z} ∧ ∀ y : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n z y ∧
      μ {y} = ∑' w, μ {w} * countableKernelPower K n w y ∧
      μ {z} * countableKernelPower K n z y ≤ μ {y} ∧
      0 < μ {z} * countableKernelPower K n z y := by
  obtain ⟨z,hz⟩ := sourceMeasure_has_positive_atom μ hm.1
  refine ⟨z,hz,fun y => ?_⟩
  obtain ⟨n,hn,hp⟩ := hi z y
  refine ⟨n,hn,hp,?_,subinvariantWeight_mul_kernelPower_le K _ (fun w => (hm.2.2 w).le) n z y,
    ENNReal.mul_pos hz.ne' hp.ne'⟩
  simpa only [mul_comm] using (invariantENNWeight_kernelPower K _ hm.2.2 n y).symm

theorem irreducible_invariant_normalize_at_state (K : E → E → ℝ≥0∞)
    (hi : ∀ u v, sourceKernelLeads K u v) (μ : Measure E) (hm : chapterInvariantMeasure K μ)
    (x : E) : 0 < μ {x} ∧ chapterInvariantMeasure K ((μ {x})⁻¹ • μ) ∧
    ((μ {x})⁻¹ • μ) {x} = 1 := by
  have hp := invariantENNWeight_pos_of_irreducible K _ hm.2.2 (sourceMeasure_has_positive_atom μ hm.1) hi x
  have hf := hm.2.1 x
  have hpos : 0 < (μ {x})⁻¹.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hf)
    (ENNReal.inv_ne_top.mpr hp.ne')
  have h := invariant_measure_positive_multiple K μ hm _ hpos
  rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp.ne')] at h
  exact ⟨hp,h,ENNReal.inv_mul_cancel hp.ne' hf⟩

theorem normalized_measure_dominates_killed_prefix (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y,K x y=1) (μ : Measure E) (hm : chapterInvariantMeasure K μ) (x : E)
    (hx : μ {x}=1) :
    (∀ y : E, μ {y} = μ {x} * K x y + ∑' z, if z=x then 0 else μ {z} * K z y) ∧
    (∀ n : ℕ, ∀ y ≠ x, (∑ k : Fin n, actualReturnKilledMarginal K hr x (k.val+1) y) ≤ μ {y}) ∧
    ∀ y, canonicalReturnOccupationWeight K hr x y ≤ μ {y} := by
  refine ⟨fun y => ?_,fun n y hy => ?_,canonicalReturnOccupation_le_normalized_invariant K hr x _ hm.2.2 hx⟩
  · calc
      μ {y} = ∑' z, μ {z} * K z y := by simpa only [mul_comm] using (hm.2.2 y).symm
      _ = _ := CompleteLattice.summable.tsum_eq_add_tsum_ite' (f := fun z => μ {z} * K z y) x
  · have h := killedOccupation_prefix_le_invariant K x _ (actualReturnKilledMarginal_zero K hr x)
      (actualReturnKilledMarginal_succ K hr x) _ hm.2.2 hx (n+1) y
    simpa only [Fin.sum_univ_succ,Fin.val_zero,actualReturnKilledMarginal_zero,ite_eq_right hy,
      zero_add,Fin.val_succ] using h

end ProSto.Markov
