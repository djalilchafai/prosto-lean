import ProSto.Brownian.ItoSourceSquareL1Continuity
import Mathlib.Probability.Martingale.Basic

/-! An original-filtration L1 martingale limit principle. Raw adaptation
and AE representative identification are kept explicit; the source
construction supplies them, rather than assuming a martingale target. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_L1_martingale_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (Q : ℕ → ℝ≥0 → Ω → ℝ)
    (hQ : ∀ n, Martingale (Q n) F P) (L : ℝ≥0 → Lp ℝ 1 P)
    (hL : ∀ t, Tendsto (fun n => (hQ n |>.integrable t).toL1 (Q n t)) atTop (𝓝 (L t)))
    (M : ℝ≥0 → Ω → ℝ) (hM : StronglyAdapted F M)
    (hML : ∀ t, M t =ᵐ[P] (L t : Ω → ℝ)) : Martingale M F P := by
  have hCE (s t : ℝ≥0) (hst : s ≤ t) (n : ℕ) :
      sourceItoConditionalL1 P F s ((hQ n |>.integrable t).toL1 (Q n t)) =
        (hQ n |>.integrable s).toL1 (Q n s) := by
    apply Lp.ext
    exact (sourceItoConditionalL1_ae P F s _).trans
      ((condExp_congr_ae (Integrable.coeFn_toL1 (hQ n |>.integrable t))).trans
        ((hQ n).2 s t hst |>.trans (Integrable.coeFn_toL1 (hQ n |>.integrable s)).symm))
  have hCL (s t : ℝ≥0) (hst : s ≤ t) : sourceItoConditionalL1 P F s (L t)=L s := by
    have hh := (sourceItoConditionalL1 P F s).continuous.tendsto (L t) |>.comp (hL t)
    have he : (fun n => sourceItoConditionalL1 P F s ((hQ n |>.integrable t).toL1 (Q n t))) =
        (fun n => (hQ n |>.integrable s).toL1 (Q n s)) := funext (hCE s t hst)
    change Tendsto (fun n => sourceItoConditionalL1 P F s ((hQ n |>.integrable t).toL1 (Q n t))) atTop _ at hh
    rw [he] at hh
    exact tendsto_nhds_unique hh (hL s)
  refine ⟨hM,?_⟩
  intro s t hst
  have hc := sourceItoConditionalL1_ae P F s (L t)
  rw [hCL s t hst] at hc
  exact (condExp_congr_ae (hML t)).trans (hc.symm.trans (hML s).symm)

end
end ProSto.Brownian
