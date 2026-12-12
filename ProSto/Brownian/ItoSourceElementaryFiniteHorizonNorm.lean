import ProSto.Brownian.ItoSourceDyadicRefinementIsometry

/-! Elementary finite-horizon support and exact transport of its L2 norm
from all real time to the actual finite time×probability measure. The sole
(0,T] versus [0,T) discrepancy is handled as a null deterministic time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSourceElementaryCadlagIntegrand_zero_outside {Ω : Type*}
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ)
    (N : ℕ) (r : ℝ) (hr : r ∉ Ico (τ 0 : ℝ) (τ N : ℝ)) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand τ U N r ω=0 := by
  classical
  unfold itoSourceElementaryCadlagIntegrand
  apply Finset.sum_eq_zero
  intro i hi
  apply ite_eq_right
  intro hri
  apply hr
  have hlo : (τ 0 : ℝ)≤τ i := by exact_mod_cast hτ (Nat.zero_le i)
  have hhi : (τ (i+1) : ℝ)≤τ N := by exact_mod_cast hτ (Finset.mem_range.mp hi)
  exact ⟨hlo.trans hri.1,hri.2.trans_le hhi⟩

lemma itoSourceDyadicIntegrand_zero_outside {Ω : Type*}
    (T : ℝ≥0) (U : ℕ → Ω → ℝ) (m : ℕ) (r : ℝ)
    (hr : r ∉ Ico (0 : ℝ) (T : ℝ)) (ω : Ω) :
    itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) r ω=0 := by
  apply itoSourceElementaryCadlagIntegrand_zero_outside _ (itoSourceDyadicGrid_monotone T m)
  simpa only [itoSourceDyadicGrid_zero,itoSourceDyadicGrid_terminal,NNReal.coe_zero] using hr

/-- Exact finite-horizon norm for differences of arbitrary dyadic elementary
integrands, even when their dyadic levels are unrelated. -/
theorem itoSourceDyadic_difference_finite_horizon_norm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (m n : ℕ) (U V : ℕ → Ω → ℝ) :
    eLpNorm (fun p : ℝ × Ω =>
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T n) V (2^n) p.1 p.2) 2
        ((volume : Measure ℝ).prod P) =
    eLpNorm (fun p : ℝ × Ω =>
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T n) V (2^n) p.1 p.2) 2
        (itoSourceTimeProbability P T) := by
  let f : ℝ × Ω → ℝ := fun p =>
    itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T n) V (2^n) p.1 p.2
  change eLpNorm f 2 _=eLpNorm f 2 _
  rw [itoSourceTimeProbability,Measure.restrict_prod_eq_prod_univ,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet]
  apply eLpNorm_congr_ae
  have hne := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := P)).ae ((volume : Measure ℝ).ae_ne 0)
  filter_upwards [hne] with p hp
  by_cases hs : p ∈ Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω)
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs]
    have hout : p.1 ∉ Ico (0 : ℝ) (T : ℝ) := by
      intro hmem
      apply hs
      exact ⟨⟨lt_of_le_of_ne hmem.1 hp.symm,hmem.2.le⟩,mem_univ p.2⟩
    simp only [f,itoSourceDyadicIntegrand_zero_outside T U m p.1 hout p.2,
      itoSourceDyadicIntegrand_zero_outside T V n p.1 hout p.2,sub_self]

end
end ProSto.Brownian
