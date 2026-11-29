import ProSto.Brownian.BmdmSourceIncrementProducts

/-! Both source martingale properties with the literal separate L1/L2
initial-value assumptions, including genuinely random initial values. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownianFromStart.compensated_product_martingale
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j k : Fin d)
    (h0j : MemLp (fun ω => B 0 ω j) 2 P) (h0k : MemLp (fun ω => B 0 ω k) 2 P) :
    Martingale (fun t ω => B t ω j*B t ω k-(t : ℝ)*(if j=k then 1 else 0)) F P := by
  have hj := hB.coordinate_memLp_of_initial j h0j
  have hk := hB.coordinate_memLp_of_initial k h0k
  exact (compensated_coordinate_product_martingale P F
    (fun t ω => B t ω j) (fun t ω => B t ω k) (if j=k then 1 else 0)
    (fun t => ((measurable_pi_apply j).comp (hB.adapted t)).stronglyMeasurable)
    (fun t => ((measurable_pi_apply k).comp (hB.adapted t)).stronglyMeasurable)
    (fun t => (hj t).integrable (by norm_num)) (fun t => (hk t).integrable (by norm_num))
    (fun s t => ((hj t).sub (hj s)).integrable_mul ((hk t).sub (hk s)))
    (fun s t => (hj t).integrable_mul (hk s))
    (fun s t => (hj s).integrable_mul (hk t))
    (fun s => (hj s).integrable_mul (hk s)) (fun _ => integrable_const _)
    (fun s t hst => hB.coordinate_conditional_mean j (h0j.integrable (by norm_num)) s t hst)
    (fun s t hst => hB.coordinate_conditional_mean k (h0k.integrable (by norm_num)) s t hst)
    (fun s t hst => hB.increment_product_conditional s t hst j k)).1

theorem bmdm_full_source_theorem (hB : IsSourceFilteredBrownianFromStart d P F B) :
    (Integrable (B 0) P → ∀ j : Fin d, Martingale (fun t ω => B t ω j) F P) ∧
    (MemLp (B 0) 2 P → ∀ j k : Fin d,
      Martingale (fun t ω => B t ω j*B t ω k-(t : ℝ)*(if j=k then 1 else 0)) F P) := by
  constructor
  · intro h0 j
    have hj : MemLp (fun ω => B 0 ω j) 1 P := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp_memLp'
          (memLp_one_iff_integrable.mpr h0)
    exact hB.coordinate_martingale j (memLp_one_iff_integrable.mp hj)
  · intro h0 j k
    have hc (i : Fin d) : MemLp (fun ω => B 0 ω i) 2 P := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp' h0
    exact hB.compensated_product_martingale j k (hc j) (hc k)

end ProSto.Brownian
