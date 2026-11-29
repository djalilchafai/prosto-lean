import ProSto.Markov.ReturnEpochFrequencySqueeze

/-! Source `ergoret`: a finite initial path segment has no effect on the
occupation-frequency limit. -/
open Filter
open scoped Topology
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem singletonVisitCount_add (x : E) (ω : ℕ → E) (t n : ℕ) :
    singletonVisitCount x ω (n+t) = singletonVisitCount x ω t +
      singletonVisitCount x (fun i => ω (t+i)) n := by
  unfold singletonVisitCount
  rw [Nat.add_comm n t, Finset.sum_range_add]

/-- Restoring the original trajectory after its first finite entrance. -/
theorem singletonVisitFrequency_of_shift (x : E) (ω : ℕ → E) (t : ℕ) (L : ℝ)
    (h : Tendsto (fun n => (singletonVisitCount x (fun i => ω (t+i)) n : ℝ)/(n : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun n => (singletonVisitCount x ω n : ℝ)/(n : ℝ)) atTop (𝓝 L) := by
  apply (tendsto_add_atTop_iff_nat t).mp
  have hden : Tendsto (fun n : ℕ => ((n+t : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat t)
  have hi := tendsto_inv_atTop_zero.comp hden
  have hfac : Tendsto (fun n : ℕ => (n : ℝ)/((n+t : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => 1 - (t : ℝ)*(((n+t : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnt : ((n+t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n+t ≠ 0 by omega)
    push_cast
    field_simp
    <;> ring
  have hpre : Tendsto (fun n : ℕ => (singletonVisitCount x ω t : ℝ)/((n+t : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hi
  have hp := hpre.add (h.mul hfac)
  have he : (fun n : ℕ => (singletonVisitCount x ω (n+t) : ℝ)/((n+t : ℕ) : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => (singletonVisitCount x ω t : ℝ)/((n+t : ℕ) : ℝ) +
        ((singletonVisitCount x (fun i => ω (t+i)) n : ℝ)/(n : ℝ))*
          ((n : ℝ)/((n+t : ℕ) : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [singletonVisitCount_add, Nat.cast_add]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    <;> ring
  simpa using hp.congr' he.symm

end ProSto.Markov
