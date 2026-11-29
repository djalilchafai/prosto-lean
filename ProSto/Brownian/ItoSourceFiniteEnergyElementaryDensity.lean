import ProSto.Brownian.ItoSourceElementaryDyadicDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Derived elementary time×probability L2 density for the explicit finite
expected-energy class. The mesh is chosen after bounded value truncation,
so fixed-time L2 hypotheses are not inferred from a time integral. This is
an approximation prerequisite, not the completed Itô integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

/-- A genuine sequence of finite elementary adapted integrands approximates
H in the actual finite-horizon time×probability L2 norm. All coefficients
are bounded truncations of original past values. -/
theorem itoSource_finite_energy_elementary_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ q : ℕ → ℕ, Tendsto (fun n : ℕ => eLpNorm (fun p : ℝ × Ω =>
      itoSourceDyadicElementary (itoSourceClippedProcess H (n : ℝ≥0)) T (q n) p.1 p.2 -
        H (Real.toNNReal p.1) p.2) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  classical
  let G (n : ℕ) := itoSourceClippedProcess H (n : ℝ≥0)
  let L : ℝ × Ω → ℝ := fun p => H (Real.toNNReal p.1) p.2
  let C (n : ℕ) : ℝ × Ω → ℝ := fun p => G n (Real.toNNReal p.1) p.2
  let A (n m : ℕ) : ℝ × Ω → ℝ := fun p => itoSourceDyadicElementary (G n) T m p.1 p.2
  let ε (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/((n : ℝ)+1))
  have hεpos (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ε,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  have hmesh (n : ℕ) : ∃ m : ℕ, eLpNorm (A n m-C n) 2 (itoSourceTimeProbability P T) < ε n := by
    have hm := itoSourceClippedProcess_adapted F H hH (n : ℝ≥0)
    have hh := itoSource_bounded_cadlag_elementary_L2 P (G n)
      (fun t => (hm t).mono (F.le t) le_rfl)
      (itoSourceClippedProcess_cadlag_ae P H hc (n : ℝ≥0)) n (Nat.cast_nonneg n)
      (fun t ω => itoSourceClip_abs_le _ _) T
    have he (m : ℕ) : (A n m-C n) = (fun p : ℝ × Ω =>
        itoSourceDyadicElementary (G n) T m p.1 p.2-G n (Real.toNNReal p.1) p.2) := by
      funext p
      rfl
    have ht : Tendsto (fun m => eLpNorm (A n m-C n) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
      simpa only [he] using hh
    exact ((tendsto_order.mp ht).2 (ε n) (hεpos n)).exists
  choose q hq using hmesh
  have hsmall : Tendsto (fun n => eLpNorm (A n (q n)-C n) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
      (fun _ => zero_le) (fun n => (hq n).le)
  have hclip : Tendsto (fun n => eLpNorm (C n-L) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) :=
    itoSourceClippedProcess_L2_approximation P F H hH hc T hE
  have hsum : Tendsto (fun n => eLpNorm (A n (q n)-C n) 2 (itoSourceTimeProbability P T)+
      eLpNorm (C n-L) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
    simpa only [add_zero] using hsmall.add hclip
  have hb (n : ℕ) : eLpNorm (A n (q n)-L) 2 (itoSourceTimeProbability P T) ≤
      eLpNorm (A n (q n)-C n) 2 (itoSourceTimeProbability P T)+
        eLpNorm (C n-L) 2 (itoSourceTimeProbability P T) := by
    have he : A n (q n)-L=(A n (q n)-C n)+(C n-L) := by
      funext p
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  refine ⟨q, ?_⟩
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hb
  have he (n : ℕ) : (A n (q n)-L) = (fun p : ℝ × Ω =>
      itoSourceDyadicElementary (itoSourceClippedProcess H (n : ℝ≥0)) T (q n) p.1 p.2-
        H (Real.toNNReal p.1) p.2) := by
    funext p
    rfl
  simpa only [he] using ht

end
end ProSto.Brownian
