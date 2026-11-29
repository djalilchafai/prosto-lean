import Mathlib

/-! Finitely many genuine scalar L² remainders give a genuine joint L²
remainder. The proof decomposes the actual Euclidean vector into coordinate
vectors and uses the L² triangle inequality. -/
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_finite_L2_remainders {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (R : ℕ → ι → Ω → ℝ) (hm : ∀ n i, Measurable (R n i))
    (hr : ∀ i, Tendsto (fun n => eLpNorm (R n i) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => toLp 2 (fun i => R n i ω)) 2 P) atTop (𝓝 0) := by
  classical
  let S := fun n i ω => (PiLp.single 2 i (R n i ω) : EuclideanSpace ℝ ι)
  have hS (n : ℕ) (i : ι) : Measurable (S n i) := by
    apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    by_cases h : j=i
    · subst j
      simpa only [Pi.single_eq_same] using hm n i
    · simpa only [Pi.single_eq_of_ne h] using
        (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  have hnorm (n : ℕ) (i : ι) : eLpNorm (S n i) 2 P = eLpNorm (R n i) 2 P :=
    eLpNorm_congr_norm_ae (hS n i).aestronglyMeasurable (hm n i).aestronglyMeasurable
      (Eventually.of_forall fun ω => PiLp.norm_single 2 (fun _ : ι => ℝ) i (R n i ω))
  have he (n : ℕ) : (fun ω => toLp 2 (fun i => R n i ω)) = ∑ i, S n i := by
    funext ω
    ext j
    simp only [Finset.sum_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, S, PiLp.ofLp_single, Pi.single_apply]
    simp
  have hb (n : ℕ) : eLpNorm (fun ω => toLp 2 (fun i => R n i ω)) 2 P ≤
      ∑ i, eLpNorm (R n i) 2 P := by
    rw [he]
    exact (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq
      (Finset.sum_congr rfl (fun i _ => hnorm n i))
  have hh : Tendsto (fun n => ∑ i, eLpNorm (R n i) 2 P) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hr i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hb)

end ProSto.Brownian
